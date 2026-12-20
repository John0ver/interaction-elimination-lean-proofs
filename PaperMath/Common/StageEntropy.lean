module

public import PaperMath.Common.MinorityEntropy
public import PaperMath.Common.RetainedDistribution
public import PaperMath.Appendix.ARankSums

/-! B.39–B.46, finite slices. Fix the tapes and noise arrays, and let
a hit identify one current root from just the raw paid string and prior
truths. This statement makes no independence assumption on the posterior. -/
@[expose] public section
namespace PaperMath.TranscriptEntropy
noncomputable section
open FiniteConditioning RetainedAccounting
open scoped Classical
variable {ι : Type*} [Fintype ι] {m : ℕ}
local instance (stage : ι → Fin m) (j : Fin m) :
    DecidableEq {i // (stage i).val = j.val} := Classical.decEq _

def shown (stage : ι → Fin m) (T : (ι → ZMod 2) → List Bool)
    (t : ℕ) (x : ι → ZMod 2) :=
  prefixView stage t (x,label T x)

theorem chain_slice (stage : ι → Fin m) (T : (ι → ZMod 2) → List Bool)
    (p : (ι → ZMod 2) → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ j : Fin m, ∑ c, marginal p (shown stage T j.val) c *
      finiteEntropy (conditional p (shown stage T j.val) (currentRestriction stage j.val) c)) =
      finiteEntropy p - finiteEntropy (marginal p (label T)) := by
  let f := shown stage T
  have hc := entropy_chain hp f (fun j : Fin m => ⇑(currentRestriction stage j.val))
    (fun j x y => prefixView_successor_fibers stage j (x,label T x) (y,label T y))
  have h0 : finiteEntropy (marginal p (f 0)) = finiteEntropy (marginal p (label T)) :=
    entropy_eq_of_fibers p _ _ (fun x y => prefixView_zero_fibers stage (x,label T x) (y,label T y))
  have hm : finiteEntropy (marginal p (f m)) = finiteEntropy p := by
    have h := entropy_eq_of_fibers p (f m) id (by
      intro x y
      rw [show f m x = prefixView stage m (x,label T x) from rfl,
        show f m y = prefixView stage m (y,label T y) from rfl,prefixView_end_fibers]
      exact ⟨fun e => congrArg Prod.fst e, fun e => by cases e; rfl⟩)
    have hid : marginal p id = p := by
      funext x
      unfold marginal
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        exact ite_eq_right hy
      · simp
    rwa [hid] at h
  rwa [hm,h0] at hc

theorem entropy_hit_bound (stage : ι → Fin m) (hw : ∀ j, stageWidth stage j ≤ 4)
    (T : (ι → ZMod 2) → List Bool) (hit : Fin m → (ι → ZMod 2) → Prop)
    (hd : ∀ j x y, T x = T y → (∀ i, (stage i).val < j.val → x i = y i) →
        hit j x → hit j y → currentRestriction stage j.val x = currentRestriction stage j.val y)
    (p : (ι → ZMod 2) → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    finiteEntropy p ≤ (2 * (∑ x, p x * (T x).length) + 1 + (m:ℝ) / 32 +
      10 * ∑ x, p x * ∑ j, miss (hit j) x) * Real.log 2 := by
  have hb (j : Fin m) :
      (∑ c, marginal p (shown stage T j.val) c *
        finiteEntropy (conditional p (shown stage T j.val) (currentRestriction stage j.val) c)) ≤
        (1/32 + 10 * ∑ x, p x * miss (hit j) x) * Real.log 2 := by
    apply conditional_single_choice p hp hs _ _ _ (hit j)
    · intro x y he
      obtain ⟨ht,hprev⟩ := (prefixView_fibers stage j.val (x,label T x) (y,label T y)).mp he
      exact hd j x y ((label_eq T x y).mp ht) hprev
    · rw [Fintype.card_fun,ZMod.card]
      exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) (hw j)).trans (by norm_num)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [chain_slice stage T p hp,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum] at h
  linarith only [h,appendix_B39 T p hp hs]

theorem uniform_hit_bound (stage : ι → Fin m) (hw : ∀ j, stageWidth stage j ≤ 4)
    (T : (ι → ZMod 2) → List Bool) (hit : Fin m → (ι → ZMod 2) → Prop)
    (hd : ∀ j x y, T x = T y → (∀ i, (stage i).val < j.val → x i = y i) →
        hit j x → hit j y → currentRestriction stage j.val x = currentRestriction stage j.val y) :
    (Fintype.card ι : ℝ) * Fintype.card (ι → ZMod 2) ≤
      2 * (∑ x, ((T x).length:ℝ)) + (1 + (m:ℝ)/32) * Fintype.card (ι → ZMod 2) +
      10 * ∑ x, ∑ j, miss (hit j) x := by
  let N := (Fintype.card (ι → ZMod 2) : ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let p := fun _ : ι → ZMod 2 => 1/N
  have hp (x) : 0 ≤ p x := by unfold p; positivity
  have hs : ∑ x, p x = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn.ne'
  have he := entropy_ge_neg_log_bound p hp hs (by positivity : 0 < 1/N) (fun _ => le_rfl)
  rw [one_div,Real.log_inv,neg_neg] at he
  have hh := he.trans (entropy_hit_bound stage hw T hit hd p hp hs)
  rw [show Real.log N = Fintype.card ι * Real.log 2 from log_card_binaryWords] at hh
  have ht := le_of_mul_le_mul_right hh (Real.log_pos (by norm_num : (1:ℝ)<2))
  simp only [p,← Finset.mul_sum] at ht
  change (Fintype.card ι:ℝ) * N ≤ 2 * _ + _ * N + _
  field_simp at ht
  linarith

end
end PaperMath.TranscriptEntropy
