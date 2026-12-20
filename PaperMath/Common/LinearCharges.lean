module

public import PaperMath.Common.LinearStageRecord
public import PaperMath.Appendix.ARankSums
public import PaperMath.Common.D2Fee

/-! F.29 for an arbitrary family of legal subspaces. Communication is
the sum of dimensions. The verification cost sums the masses of the
individual kernels. The proposal and fallback terms are left separate. -/
@[expose] public section
namespace PaperMath.LinearStageExecution
noncomputable section
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}
local instance linearEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

def size {stage : ι → Fin m} (V : Spaces stage) : ℝ :=
  ((∑ j, Module.finrank (ZMod 2) (V j) : ℕ) : ℝ)

def mass {stage : ι → Fin m} (V : Spaces stage) : ℝ :=
  ∑ j, tau 0 (orthogonal (V j) : Set ({i // (stage i).val = j.val} → ZMod 2))

omit [Fintype ι] in
theorem size_nonneg {stage : ι → Fin m} (V : Spaces stage) : 0 ≤ size V := Nat.cast_nonneg _
theorem mass_nonneg {stage : ι → Fin m} (V : Spaces stage) : 0 ≤ mass V :=
  Finset.sum_nonneg fun _ _ => tau_nonneg _ _

theorem cost_split {stage : ι → Fin m} (V : Spaces stage) :
    size V + mass V = ∑ j, linearObjective (V j) := by
  simp only [size,mass,linearObjective,Nat.cast_sum,Finset.sum_add_distrib]

theorem sum_bound (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (V : Spaces stage)
    (δ : ℝ) (hR : 1 ≤ Fintype.card ι) :
    (∑ j, Bound A stage δ j V) = (2^34:ℝ) *
      (Real.log (1/δ) * mass V + RankSums.P (stageWidth stage) +
       Real.log (1/δ) / (Fintype.card ι:ℝ)^2) := by
  have hR0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hwidth : (∑ j, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    rw [← Nat.cast_sum, stageWidth_sum]
  unfold Bound FiniteCellExecution.callBound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hwidth]
  change (2^34:ℝ) * (mass V * Real.log (1/δ) + RankSums.P (stageWidth stage) + _) = _
  rw [mul_comm (mass V)]
  congr 1
  field_simp [hR0]

namespace Plan
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ : ℝ} {V : Spaces stage}
  (P : Plan A stage δ V)

def meanCalls (x : ι → ZMod 2) :=
  ∑ z, P.recordLaw (P.encode (A.mulVec x)) x z * (P.recordCalls (P.encode (A.mulVec x)) z:ℝ)

def meanFee (w γ : ℝ) (x : ι → ZMod 2) :=
  ∑ z, P.recordLaw (P.encode (A.mulVec x)) x z *
    (γ * size V + w * (P.recordCalls (P.encode (A.mulVec x)) z:ℝ))

theorem meanFee_eq (w γ : ℝ) (x : ι → ZMod 2) :
    P.meanFee w γ x = γ * size V + w * P.meanCalls x := by
  unfold meanFee meanCalls
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,P.recordLaw_sum,one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem appendix_F29 (hR : 1 ≤ Fintype.card ι) {w : ℝ} (hw : 0 ≤ w) (γ : ℝ)
    (x : ι → ZMod 2) :
    P.meanFee w γ x ≤ γ * size V + w * ((2^34:ℝ) *
      (Real.log (1/δ) * mass V + RankSums.P (stageWidth stage) +
        Real.log (1/δ) / (Fintype.card ι:ℝ)^2)) := by
  rw [P.meanFee_eq,← sum_bound A stage V δ hR]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.record_expected_calls x) hw)

end Plan
end
end PaperMath.LinearStageExecution
