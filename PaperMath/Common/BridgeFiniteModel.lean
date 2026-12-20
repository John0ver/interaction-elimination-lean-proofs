module

public import PaperMath.Common.BridgeAdmissible

/-! Finite worst fee is equivalent to finite worldwise integrals. Both directions preserve the same experiment, terminal ledger, leaf condition and fixed matrix. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
open scoped ENNReal
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m} {f : Profile ι}

namespace Admissible
variable (P : Admissible W)

def finiteModel (h : P.value ≠ ∞) : Model W P.profile where
  A := P.A
  E := P.E
  X := P.X
  matrix := P.matrix
  stage := P.stage
  noise := P.noise
  bit := P.bit
  parser := P.parser
  allowed := P.allowed
  expert := P.expert
  abandonment := P.abandonment
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable := P.reliable
  C := P.C
  ends := P.ends
  integrable := P.integrable h
  actual _ _ := rfl

def finiteLinear (h : P.value ≠ ∞) (Q : P.Linear) : (P.finiteModel h).Linear where
  index := Q.index
  finite := Q.finite
  S := Q.S
  legal := Q.legal
  labels := Q.labels
  code := Q.code
  phase := Q.phase
  emitted := Q.emitted

end Admissible

namespace Model
variable (P : Model W f)

def raw : Admissible W where
  A := P.A
  E := P.E
  X := P.X
  matrix := P.matrix
  stage := P.stage
  noise := P.noise
  bit := P.bit
  parser := P.parser
  allowed := P.allowed
  expert := P.expert
  abandonment := P.abandonment
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable := P.reliable
  C := P.C
  ends := P.ends

def rawLinear (Q : P.Linear) : P.raw.Linear where
  index := Q.index
  finite := Q.finite
  S := Q.S
  legal := Q.legal
  labels := Q.labels
  code := Q.code
  phase := Q.phase
  emitted := Q.emitted

theorem raw_profile : P.raw.profile = f := funext fun x => funext fun b => P.actual b x

theorem raw_expected (x : ι → ZMod 2) (b : Bool) :
    P.raw.expected x b = ENNReal.ofReal (f x b) := by
  rw [← P.actual b x]
  exact (ofReal_integral_eq_lintegral_ofReal (P.integrable b x)
    (Filter.Eventually.of_forall (P.raw.nonneg x b))).symm

theorem raw_finite : P.raw.value ≠ ∞ := by
  have h : P.raw.value ≤ ENNReal.ofReal (worst f) := by
    refine iSup_le fun x => iSup_le fun b => ?_
    rw [P.raw_expected]
    exact ENNReal.ofReal_le_ofReal (le_worst f x b)
  exact ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)

theorem raw_value : P.raw.value = ENNReal.ofReal (worst f) :=
  (P.raw.value_ofReal P.raw_finite).trans (by rw [P.raw_profile])

include P in
theorem worst_nonneg : 0 ≤ worst f :=
  have h : 0 ≤ f 0 false := by rw [← P.raw_profile]; exact P.raw.profile_nonneg _ _
  h.trans (le_worst _ _ _)

end Model

end
end PaperMath.Bridge
