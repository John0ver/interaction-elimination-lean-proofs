module

public import PaperMath.Common.BridgeEvidenceModel
public import PaperMath.Common.BridgeMain

/-! N.4 at the level of all attainable profiles. Both directions preserve costs, initial access, and the legality and decoding of a fixed linear label. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Coordinates

open Evidence
variable (W : Workflow ι ρ m) (T : Basis W.stage)

theorem undo_profile (f : Profile ι) : pull T (fun z => f ((basisMap T).symm z)) = f := by
  funext x b
  simp [pull]

theorem profiles :
    let V := classes (standard W T)
    (raw W T).ongoing = pull T '' V.ongoing ∧
    (raw W T).initial = pull T '' V.initial ∧
    (raw W T).linear = pull T '' V.linear := by
  refine ⟨?_,?_,?_⟩
  · ext f
    constructor
    · rintro ⟨P⟩
      exact ⟨_,⟨Forward.model P⟩,undo_profile W T f⟩
    · rintro ⟨g,⟨P⟩,rfl⟩
      exact ⟨Backward.model P⟩
  · ext f
    constructor
    · rintro ⟨P,q,hq⟩
      exact ⟨_,⟨Forward.model P,q,Forward.timing P hq⟩,undo_profile W T f⟩
    · rintro ⟨g,⟨P,q,hq⟩,rfl⟩
      exact ⟨Backward.model P,q,Backward.timing P hq⟩
  · ext f
    constructor
    · rintro ⟨P,⟨D⟩⟩
      exact ⟨_,⟨Forward.model P,⟨Forward.linear P D⟩⟩,undo_profile W T f⟩
    · rintro ⟨g,⟨P,⟨D⟩⟩,rfl⟩
      exact ⟨Backward.model P,⟨Backward.linear P D⟩⟩

theorem optimum :
    let V := classes (standard W T)
    (raw W T).ad = V.ad ∧ (raw W T).pre = V.pre ∧ (raw W T).lin = V.lin := by
  obtain ⟨h₁,h₂,h₃⟩ := profiles W T
  unfold Classes.ad Classes.pre Classes.lin
  rw [h₁,h₂,h₃,optimum_eq,optimum_eq,optimum_eq]
  exact ⟨rfl,rfl,rfl⟩

theorem geometric (hp : W.Matched) (hr : (standard W T).Regime) :
    let V := standard W T
    let S := raw W T
    (small * W.γ * V.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ D2.feeConstant * W.γ * V.phi) ∧
    (small * W.γ * V.psi ≤ S.lin ∧ S.lin ≤ D2.feeConstant * W.γ * V.psi) ∧
    S.pre ≤ S.lin := by
  obtain ⟨a,b,c⟩ := optimum W T
  dsimp only
  rw [a,b,c]
  exact theorem_31 (standard W T) hp hr

end Coordinates

end
end PaperMath.Bridge
