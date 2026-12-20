module

public import PaperMath.Common.FiniteCoordinateLaw
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Independent selection with fractional certificate probabilities, PDF 92. -/
@[expose] public section
namespace PaperMath.FractionalMask
noncomputable section
open scoped Classical
open FiniteCoordinateLaw
variable {ι : Type*} [Fintype ι]

def bit (a : ι → ℝ) (i : ι) (b : Bool) : ℝ := if b then a i else 1 - a i

def law (a : ι → ℝ) (mask : ι → Bool) : ℝ := weight (bit a) mask

def selected (mask : ι → Bool) : Finset ι := Finset.univ.filter (fun i => mask i = true)

omit [Fintype ι] in
theorem bit_sum (a : ι → ℝ) (i : ι) : ∑ b, bit a i b = 1 := by simp [bit]

theorem law_nonneg (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (mask : ι → Bool) : 0 ≤ law a mask := by
  apply weight_nonneg
  intro i b
  cases b
  · exact sub_nonneg.mpr (ha' i)
  · exact ha i

theorem law_sum (a : ι → ℝ) (_ha : ∀ i, 0 ≤ a i) (_ha' : ∀ i, a i ≤ 1) :
    ∑ mask, law a mask = 1 := weight_sum (bit_sum a)

theorem expected_count (a : ι → ℝ) (_ha : ∀ i, 0 ≤ a i) (_ha' : ∀ i, a i ≤ 1) :
    (∑ mask, law a mask * ((selected mask).card : ℝ)) = ∑ i, a i := by
  have card (mask : ι → Bool) :
      ((selected mask).card : ℝ) = ∑ i, if mask i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [selected]
  simp_rw [card]
  change expect (bit a) (fun mask => ∑ i, if mask i then (1 : ℝ) else 0) = _
  rw [expect_sum (bit a) (fun i mask => if mask i then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_coordinate (bit a) (bit_sum a) i (fun b => if b then (1 : ℝ) else 0)]
  simp [bit]

theorem miss_exact (a : ι → ℝ) (I : Finset ι) :
    (∑ mask, law a mask * if Disjoint (selected mask) I then 1 else 0) =
      ∏ i ∈ I, (1 - a i) := by
  let pass (i : ι) (b : Bool) : ℝ := if i ∈ I ∧ b = true then 0 else 1
  have hp (mask : ι → Bool) : (if Disjoint (selected mask) I then (1 : ℝ) else 0) =
      ∏ i, pass i (mask i) := by
    by_cases h : Disjoint (selected mask) I
    · rw [ite_eq_left h]
      symm
      apply Finset.prod_eq_one
      intro i _
      exact ite_eq_right (fun hi => Finset.disjoint_left.mp h
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩) hi.1)
    · rw [ite_eq_right h]
      obtain ⟨i, hi, hiI⟩ := Finset.not_disjoint_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (show pass i (mask i) = 0 from ite_eq_left ⟨hiI, (Finset.mem_filter.mp hi).2⟩)).symm
  let w := fun i b => bit a i b * pass i b
  have hprod (mask : ι → Bool) : law a mask * (if Disjoint (selected mask) I then 1 else 0) =
      ∏ i, w i (mask i) := by
    rw [hp]
    simp only [w, Finset.prod_mul_distrib, law, weight]
  have hw (i : ι) : ∑ b, w i b = if i ∈ I then 1 - a i else 1 := by
    by_cases hi : i ∈ I <;> simp [w, bit, pass, hi]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  simp_rw [hw]
  rw [← Finset.prod_filter]
  simp

theorem miss_le (a : ι → ℝ) (_ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (I : Finset ι) :
    (∑ mask, law a mask * if Disjoint (selected mask) I then 1 else 0) ≤
      Real.exp (-(∑ i ∈ I, a i)) := by
  rw [miss_exact, ← Finset.sum_neg_distrib, Real.exp_sum]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-a i)]) ih
      (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (ha' j))) (Real.exp_pos _).le

end
end PaperMath.FractionalMask
