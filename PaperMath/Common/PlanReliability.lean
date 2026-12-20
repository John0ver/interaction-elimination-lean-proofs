module

public import PaperMath.Common.CappedLinearPlan

/-! The failure probability is that of the full actual record. -/
@[expose] public section
namespace PaperMath.LinearStageExecution.Plan
noncomputable section
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}
  {M : Matrix ρ ι (ZMod 2)} {s : ι → Fin m} {V : Spaces s} {δ : ℝ}
local instance stateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

def Reliable (P : Plan M s δ V) : Prop :=
  ∀ x, (∑ z, P.recordLaw (P.encode (M.mulVec x)) x z *
    if P.recordFailure (P.encode (M.mulVec x)) z then 1 else 0) ≤ δ

theorem reliable (P : Plan M s δ V) (hm : 1 ≤ m) : P.Reliable :=
  P.record_risk hm

end
end PaperMath.LinearStageExecution.Plan
