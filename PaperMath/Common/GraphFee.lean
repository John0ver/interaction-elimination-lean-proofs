module

public import PaperMath.Common.GraphLogs
public import PaperMath.Common.GraphCost

/-! L.15–L.16. The short-boundary lesson supplies a fixed linear plan with the indicated fee at each word, and hence the same upper bound on the supremum. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution
variable {g : ℕ} {γ : ℝ}

theorem HighGirth.fee (h : HighGirth D g) (hγ : 0 < γ) (P : Boundary D g)
    (A : (single D h.large hγ).Scheme P.spaces) (x : Bits r) :
    A.meanFee (γ * price r) γ x ≤ charge r γ P.bits (Graph.mass P.H)
      ((r:ℝ)*Real.log ((r:ℝ)+1)) ∧
    charge r γ P.bits (Graph.mass P.H) ((r:ℝ)*Real.log ((r:ℝ)+1)) ≤
      upperCoeff * γ * unitCost r := by
  have hw := mul_pos hγ (price_pos h.pos)
  have hr : 1 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact h.pos
  constructor
  · have ha := A.appendix_F29 hr hw.le γ x
    change A.meanFee (γ * price r) γ x ≤
      γ * LinearStageExecution.size P.spaces + γ * price r *
      ((2^34:ℝ) * (L r * LinearStageExecution.mass P.spaces +
        RankSums.P (stageWidth (stage r)) + L r / (Fintype.card (Fin r):ℝ)^2)) at ha
    rw [P.bits_eq,P.mass_eq,OneBlock.acq,Fintype.card_fin] at ha
    exact ha
  · have ht := (h.access hγ).2.2
    change RankSums.P (stageWidth (stage r)) ≤ 64 * L r * (16*unitCost r) at ht
    rw [OneBlock.acq,Fintype.card_fin] at ht
    have ho := h.objective P
    rw [← cost_split,P.bits_eq,P.mass_eq] at ho
    exact charge_bound h.pos hγ (Nat.cast_nonneg _) (tau_nonneg _ _) (unit_one h.pos) ho ht

theorem HighGirth.worst (h : HighGirth D g) (hγ : 0 < γ) (P : Boundary D g)
    (A : (single D h.large hγ).Scheme P.spaces) :
    Fees.worst ((single D h.large hγ).schemeProfile A) ≤ upperCoeff * γ * scale r := by
  apply (worst_le _).mpr
  intro x _
  obtain ⟨h1,h2⟩ := h.fee hγ P A x
  obtain ⟨hl,hu⟩ := unit_compare h.pos
  exact h1.trans (h2.trans (compare_units hγ hl hu).2)

end
end PaperMath.Graph
