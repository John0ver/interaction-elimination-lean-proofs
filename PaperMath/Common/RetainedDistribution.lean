module

public import PaperMath.Common.FiniteConditionalEntropy
public import PaperMath.Common.BinaryGeometry

@[expose] public section
namespace PaperMath
namespace RetainedAccounting
noncomputable section
open scoped Classical
open FiniteConditioning
variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- A finite joint law of the world, signature, and event indicator. The true
branch is the retained event; both branches are part of the original law. -/
abbrev EventLaw (ι σ : Type*) := ((ι → ZMod 2) × σ) → Bool → ℝ

def eventMass (a : EventLaw ι σ) : ℝ := ∑ u, a u true
def retainedLaw (a : EventLaw ι σ) (u : (ι → ZMod 2) × σ) : ℝ := a u true / eventMass a

theorem eventMass_nonneg (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b) : 0 ≤ eventMass a :=
  Finset.sum_nonneg (fun u _ => ha u true)

theorem retainedLaw_nonneg (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b)
    (u : (ι → ZMod 2) × σ) : 0 ≤ retainedLaw a u :=
  div_nonneg (ha u true) (eventMass_nonneg a ha)

theorem retainedLaw_sum (a : EventLaw ι σ) (hg : 0 < eventMass a) :
    ∑ u, retainedLaw a u = 1 := by
  simp only [retainedLaw, ← Finset.sum_div]
  change eventMass a / eventMass a = 1
  exact div_self hg.ne'

/-- The uniform-world hypothesis normalizes the original joint law. -/
theorem eventLaw_sum (a : EventLaw ι σ)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ)) :
    ∑ u, ∑ b, a u b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (ι → ZMod 2) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem eventMass_le_one (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ)) :
    eventMass a ≤ 1 := by
  rw [← eventLaw_sum a hu]
  exact Finset.sum_le_sum (fun u _ =>
    Finset.single_le_sum (fun b _ => ha u b) (Finset.mem_univ true))

theorem retained_world_cap (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ))
    (hg : 0 < eventMass a) (x : ι → ZMod 2) :
    marginal (retainedLaw a) Prod.fst x ≤
      1 / ((Fintype.card (ι → ZMod 2) : ℝ) * eventMass a) := by
  have hnum : (∑ s, a (x, s) true) ≤ 1 / (Fintype.card (ι → ZMod 2) : ℝ) := by
    rw [← hu x]
    exact Finset.sum_le_sum (fun s _ =>
      Finset.single_le_sum (fun b _ => ha (x, s) b) (Finset.mem_univ true))
  have hid : marginal (retainedLaw a) Prod.fst x = (∑ s, a (x, s) true) / eventMass a := by
    unfold marginal
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, retainedLaw]
    · intro y _ hy
      simp only [hy, ite_false]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  rw [hid]
  calc
    _ ≤ (1 / (Fintype.card (ι → ZMod 2) : ℝ)) / eventMass a :=
      div_le_div_of_nonneg_right hnum hg.le
    _ = _ := by ring

/-- Uniformity before retention, proved from the actual two-branch joint law. -/
theorem retained_world_entropy_lower (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ))
    (hg : 0 < eventMass a) :
    (Fintype.card ι : ℝ) * Real.log 2 + Real.log (eventMass a) ≤
      finiteEntropy (marginal (retainedLaw a) Prod.fst) := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have h := entropy_ge_neg_log_bound (marginal (retainedLaw a) Prod.fst)
    (marginal_nonneg (retainedLaw_nonneg a ha) _)
    ((marginal_sum _ _).trans (retainedLaw_sum a hg))
    (by positivity : 0 < 1 / ((Fintype.card (ι → ZMod 2) : ℝ) * eventMass a))
    (retained_world_cap a ha hu hg)
  simpa only [one_div, Real.log_inv, neg_neg, Real.log_mul hN.ne' hg.ne', log_card_binaryWords] using h

/-- Zero-mass signatures need no slots in the signature budget. -/
theorem finiteEntropy_le_log_support (p : σ → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hs : ∑ s, p s = 1) {M : ℕ}
    (hM : (Finset.univ.filter fun s => 0 < p s).card ≤ M) :
    finiteEntropy p ≤ Real.log (M : ℝ) := by
  let T := Finset.univ.filter fun s => 0 < p s
  have restrict (f : ℝ → ℝ) (hf : f 0 = 0) :
      (∑ s : ↥T, f (p s.val)) = ∑ s, f (p s) := by
    rw [Finset.sum_coe_sort T (fun s => f (p s))]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro s _ hn
    have hz : p s = 0 := le_antisymm (le_of_not_gt fun h =>
      hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hp s)
    rw [hz, hf]
  have hts : (∑ s : ↥T, p s.val) = 1 := (restrict id rfl).trans hs
  have ht : 0 < Fintype.card ↥T := by
    by_contra! hz
    have : IsEmpty ↥T := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    simp at hts
  have hc : Fintype.card ↥T ≤ M := by simpa only [Fintype.card_coe] using hM
  have ht' : (0 : ℝ) < Fintype.card ↥T := by exact_mod_cast ht
  have hc' : (Fintype.card ↥T : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc
  have hh := finiteEntropy_le_log_card (fun s : ↥T => p s.val) (fun s => hp s.val) hts
  unfold finiteEntropy at hh ⊢
  rw [restrict Real.negMulLog (by simp)] at hh
  exact hh.trans (Real.log_le_log ht' hc')

/-- The signature budget and retention loss use only the support on E. -/
theorem retained_entropy_deficit_le_support (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ))
    (hg : 0 < eventMass a) {M : ℕ}
    (hM : (Finset.univ.filter fun s => 0 < marginal (retainedLaw a) Prod.snd s).card ≤ M) :
    (Fintype.card ι : ℝ) -
      (finiteEntropy (retainedLaw a) - finiteEntropy (marginal (retainedLaw a) Prod.snd)) / Real.log 2 ≤
      Real.logb 2 (M : ℝ) + Real.logb 2 (1 / eventMass a) := by
  have hq := retainedLaw_nonneg a ha
  have hqs := retainedLaw_sum a hg
  have hs := (marginal_sum (retainedLaw a) Prod.snd).trans hqs
  have hsig := finiteEntropy_le_log_support (marginal (retainedLaw a) Prod.snd)
    (marginal_nonneg hq _) hs hM
  have hjoint := entropy_joint_ge hq Prod.fst Prod.snd
  have hid : marginal (retainedLaw a) (fun u => (u.1, u.2)) = retainedLaw a := by
    funext u
    unfold marginal
    rw [Finset.sum_eq_single u]
    · simp only [Prod.eta, ite_true]
    · intro v _ hv
      simp only [Prod.eta, hv, ite_false]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  rw [hid] at hjoint
  have hlow := (retained_world_entropy_lower a ha hu hg).trans hjoint
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, one_div, Real.log_inv, ← add_div]
  apply (le_div_iff₀ hlog2).mpr
  have hc : ((Fintype.card ι : ℝ) -
      (finiteEntropy (retainedLaw a) - finiteEntropy (marginal (retainedLaw a) Prod.snd)) / Real.log 2) *
      Real.log 2 = (Fintype.card ι : ℝ) * Real.log 2 -
        finiteEntropy (retainedLaw a) + finiteEntropy (marginal (retainedLaw a) Prod.snd) := by
    field_simp
    ring
  rw [hc]
  linarith

theorem retained_entropy_deficit_le (a : EventLaw ι σ) (ha : ∀ u b, 0 ≤ a u b)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ))
    (hg : 0 < eventMass a) {M : ℕ} (hM : Fintype.card σ ≤ M) :
    (Fintype.card ι : ℝ) -
      (finiteEntropy (retainedLaw a) - finiteEntropy (marginal (retainedLaw a) Prod.snd)) / Real.log 2 ≤
      Real.logb 2 (M : ℝ) + Real.logb 2 (1 / eventMass a) :=
  retained_entropy_deficit_le_support a ha hu hg ((Finset.card_le_univ _).trans hM)

end
end RetainedAccounting
end PaperMath
