module

public import PaperMath.Common.VertexBasis

/-! The finite rational inequalities for the capped certificate polytope. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] (z : ι → ZMod 2) (C : Set (ι → ZMod 2))

abbrev Index := (ι ⊕ ι) ⊕ {y // y ∈ C ∧ y ≠ z}

def lhs : Index z C → ι → ℚ
  | .inl (.inl i) => Pi.single i 1
  | .inl (.inr i) => -(Pi.single i 1)
  | .inr y => fun i => if i ∈ differingCoordinates z y.val then 1 else 0

def rhs : Index z C → ℚ
  | .inl (.inl _) => 0
  | .inl (.inr _) => -1
  | .inr _ => 1

theorem entries (k : Index z C) (i : ι) :
    lhs z C k i ∈ ({-1,0,1} : Set ℚ) ∧ rhs z C k ∈ ({-1,0,1} : Set ℚ) := by
  rcases k with (j|j)|y
  · by_cases h : i = j <;> simp [lhs,rhs,h]
  · by_cases h : i = j <;> simp [lhs,rhs,h]
  · by_cases h : i ∈ differingCoordinates z y.val <;> simp [lhs,rhs,h]

theorem constraints (a : ι → ℝ) :
    feasible (lhs z C) (rhs z C) a ↔ a ∈ cappedCertificateSet z C := by
  have h₁ i : dot (lhs z C (.inl (.inl i))) a = a i := by
    simp [dot,lhs,Pi.single_apply,cast_indicator,ite_mul]
  have h₂ i : dot (lhs z C (.inl (.inr i))) a = -a i := by
    simp [dot,lhs,Pi.single_apply,cast_indicator,ite_mul,Finset.sum_neg_distrib]
  have h₃ y : dot (lhs z C (.inr y)) a =
      ∑ i ∈ differingCoordinates z y.val, a i := by
    simp [dot,lhs,cast_indicator,ite_mul]
  constructor
  · intro h
    refine ⟨⟨fun i => ?_,fun y hy hn => ?_⟩,fun i => ?_⟩
    · simpa only [h₁,rhs,Rat.cast_zero] using h (.inl (.inl i))
    · simpa only [h₃,rhs,Rat.cast_one] using h (.inr ⟨y,hy,hn⟩)
    · simpa only [h₂,rhs,Rat.cast_neg,Rat.cast_one,neg_le_neg_iff] using h (.inl (.inr i))
  · rintro ⟨⟨hn,hc⟩,hu⟩ ((i|i)|y)
    · simpa only [h₁,rhs,Rat.cast_zero] using hn i
    · simpa only [h₂,rhs,Rat.cast_neg,Rat.cast_one,neg_le_neg_iff] using hu i
    · simpa only [h₃,rhs,Rat.cast_one] using hc y.val y.property.1 y.property.2

end
end PaperMath.RationalVertex
