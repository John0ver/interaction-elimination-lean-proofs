module

public import PaperMath.Common.BinaryRisk
public import PaperMath.Common.BinaryLower

/-! O.1. The two bounds hold for the same infimum of worst-case expected observation counts. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Bridge Transcript Transcript.Protocol BSC Observation MeasureTheory


open scoped ENNReal
variable {p δ : ℝ} (hp : 1/8 ≤ p ∧ p ≤ 3/8) (hd : 0 < δ) (he : δ ≤ 1/8)

def witness : Test p δ where
  A := Unit
  E := Unit
  X := experiment hp (BoundedBlock.repetitions (1/δ))
  zero _ := rfl
  rate _ := rfl
  bit _ := rfl
  parser _ := rfl
  allowed _ := rfl
  expert _ := rfl
  abandon _ := rfl
  privateA _ := rfl
  privateE _ := rfl
  reliable b := reliable hp b hd he
  C := ledger hp (BoundedBlock.repetitions (1/δ))
  ends b x := Filter.Eventually.of_forall fun z => by
    obtain ⟨H,h,_⟩ := stopped hp (BoundedBlock.repetitions (1/δ)) b x z
    exact ⟨H,h⟩

theorem witness_count (b : Bool) (x : World) :
    calls (witness hp hd he) b x = (BoundedBlock.repetitions (1/δ) : ℝ≥0∞) := by
  let n := BoundedBlock.repetitions (1/δ)
  change (∫⁻ z, ((ledger hp n b).queries x z () : ℝ≥0∞) ∂(experiment hp n b).μ) = _
  simp_rw [observed]
  rw [lintegral_const,measure_univ,mul_one]

theorem witness_free (b : Bool) (x : World) :
    ∀ᵐ z ∂((witness hp hd he).X b).μ, ∃ H,
      endpoint ((witness hp hd he).C b) x z H ∧ Bridge.paidWord H = [] :=
  Filter.Eventually.of_forall (stopped hp (BoundedBlock.repetitions (1/δ)) b x)

include hp hd he in
theorem optimal :
    ENNReal.ofReal (7 * Real.log (1/δ) / (16 * Real.log 7)) ≤ optimum p δ ∧
    optimum p δ ≤ ENNReal.ofReal (100 * Real.log (1/δ)) := by
  refine ⟨lower hd he p, (iInf_le maximum (witness hp hd he)).trans ?_⟩
  refine iSup_le fun b => iSup_le fun x => ?_
  rw [witness_count, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (binary_upper hd he hp).2.2.1

end
end PaperMath.Design.OneBit
