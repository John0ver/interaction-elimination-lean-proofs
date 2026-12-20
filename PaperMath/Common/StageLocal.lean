module

public import PaperMath.Common.StageGroups

/-! First-paid-bit comparison on each starting group. Weight actual correct
free submissions by 7 to the negative number of current-block observations.
If the submitted root has no strict majority, at least half of the comparison
worlds disagree with it. This averages the local test before conditioning on
any future success. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open Transcript.Protocol
open scoped Classical

theorem minority_average {α : Type*} (S : Finset α) (f g : α → ℝ)
    (hg : ∀ y, 0 ≤ g y) (hf : ∀ x ∈ S, 0 < f x →
      ∃ B ⊆ S, S.card ≤ 2 * B.card ∧ ∀ y ∈ B, f x ≤ g y) :
    ∑ x ∈ S, (f x - 2 * g x) ≤ 0 := by
  by_cases he : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast he.card_pos
    have hg0 := Finset.sum_nonneg (s := S) (fun y _ => hg y)
    have ha (x) (hx : x ∈ S) : (S.card:ℝ) * f x ≤ 2 * ∑ y ∈ S, g y := by
      by_cases h : 0 < f x
      · obtain ⟨B,hB,hn,hf'⟩ := hf x hx h
        have hn' : (S.card:ℝ) ≤ 2 * B.card := by exact_mod_cast hn
        apply (mul_le_mul_of_nonneg_right hn' h.le).trans
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have ht := (Finset.sum_le_sum hf').trans
          (Finset.sum_le_sum_of_subset_of_nonneg hB (fun y _ _ => hg y))
        rwa [Finset.sum_const,nsmul_eq_mul] at ht
      · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h)).trans (by positivity)
    have h := Finset.sum_le_sum ha
    rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,sub_nonpos]
    exact le_of_mul_le_mul_left h hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

namespace Experiment
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ) (H : Public ι) (o : List (ι × Bool))

def weightedFree (x : ι → ZMod 2) : ℝ :=
  (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p (observedBits x)
    (Transcript.Protocol.retained (X.blockMask j) (X.test e j x) (X.answer x j.val))

def prefixError (x : ι → ZMod 2) : ℝ :=
  (X.P.actual a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p (observedBits x)
    (prefixLoss (X.answer x j.val))

def difference (x : ι → ZMod 2) : ℝ :=
  X.weightedFree a e j k H o x - 2 * X.prefixError a e j k H o x

theorem weightedFree_nonneg (x : ι → ZMod 2) : 0 ≤ X.weightedFree a e j k H o x :=
  Transcript.QueryTree.mean_nonneg X.nonnegative X.le_one _ _ _ (fun b => (retained_bounds _ _ _ b).1)

theorem error_nonneg (x : ι → ZMod 2) : 0 ≤ X.prefixError a e j k H o x :=
  Transcript.QueryTree.mean_nonneg X.nonnegative X.le_one _ _ _ (prefixLoss_nonneg _)

theorem error_le_one (x : ι → ZMod 2) : X.prefixError a e j k H o x ≤ 1 :=
  Transcript.QueryTree.mean_le X.nonnegative X.le_one _ _ _ _ (fun _ => prefixLoss_le_one _ _)

theorem difference_ge (x : ι → ZMod 2) : -2 ≤ X.difference a e j k H o x := by
  unfold difference
  linarith [X.weightedFree_nonneg a e j k H o x, X.error_le_one a e j k H o x]

theorem free_only_at_entry (x : ι → ZMod 2) (hH : completed H = j.val)
    (h : 0 < X.weightedFree a e j k H o x) : X.test e j x H := by
  by_contra hn
  apply h.not_ge
  apply Transcript.QueryTree.mean_le X.nonnegative X.le_one
  intro r
  let tree := X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o
  change Transcript.Protocol.retained _ _ _ (tree.answer r) ≤ 0
  cases ht : tree.answer r with
  | none => exact le_rfl
  | some v =>
    cases v with
    | pending => exact le_rfl
    | chosen v H' obs =>
      obtain ⟨tail,he,_,_⟩ := X.P.actualTrace_record_compatible a (X.M.mulVec x) e
        (X.answer x) j.val k H o hH.le r v H' obs ht
      have hn' : ¬ X.test e j x H' := by
        intro hs
        exact hn ((hs.1.2 H ⟨tail,he.symm⟩ hH).symm ▸ hs)
      simp [Transcript.Protocol.retained,hn']

/-- On this event the expert has no current-stage bit to match. Survival
can differ in the two worlds. -/
theorem free_transfer (x y : ι → ZMod 2) (hH : completed H = j.val)
    (he : X.earlier j x = X.earlier j y) (hne : X.answer x j.val ≠ X.answer y j.val) :
    X.weightedFree a e j k H o x ≤ X.prefixError a e j k H o y := by
  have hm : X.P.Matches (X.M.mulVec x) (X.M.mulVec y) e e (X.test e j x) H := by
    intro tail _ ht
    have ht' := ht.1.2 H ⟨tail,rfl⟩ hH
    have hnil : tail = [] := by
      have hlen := congrArg List.length ht'
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hnil]
    trivial
  have h := X.P.same_prefix_transfer a (X.M.mulVec x) (X.M.mulVec y) e e
    (X.answer x) (X.answer y) j.val k H o (observedBits x) (observedBits y)
    (X.blockMask j) (X.test e j x) (earlier_answers X.stage X.u x y _ (X.earlier_eq j x y he))
    hne (X.blockMask_covers j x y he) hH.le hm X.low X.high
  exact h.trans (mul_le_of_le_one_left (X.error_nonneg a e j k H o y)
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem group_at_entry (v : ι → ZMod 2) (hH : completed H = j.val) :
    ∑ x ∈ X.peers e j v H, X.difference a e j k H o x ≤ 0 := by
  apply minority_average _ _ _ (X.error_nonneg a e j k H o)
  intro x hx hpos
  have hm := (X.free_only_at_entry a e j k H o x hH hpos).2
  have he := ((X.mem_peers e j v x H).mp hx).1
  rw [he] at hm
  refine ⟨_,Finset.filter_subset _ _,hm,?_⟩
  intro y hy
  obtain ⟨hy',hne⟩ := Finset.mem_filter.mp hy
  exact X.free_transfer a e j k H o x y hH (he.trans ((X.mem_peers e j v y H).mp hy').1.symm) hne

end Experiment
end
end PaperMath.Observation
