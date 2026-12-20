module

public import PaperMath.Common.BridgeEvidenceRaw
public import PaperMath.Common.BridgeEvidenceBasis
public import PaperMath.Common.BridgeEvidenceTransfer
public import PaperMath.Common.BridgeRecodeModel

/-! Both directions of the change of coordinates. Couple the same tapes and response noise, retain the full read sequence and paid word, and match every success event. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Coordinates

open Evidence
def standard (W : Workflow ι ρ m) (T : Basis W.stage) :=
  Recode.replace W (reform T W.M)

namespace Forward
variable {W : Workflow ι ρ m} {T : Basis W.stage} {f : Profile ι} (P : Raw W T f)

def exp (b : Bool) : Observation.Experiment ι ρ P.A P.E m where
  M := reform T W.M
  stage := W.stage
  P := rules (answerEquiv T) (P.X b).P
  privateA := (P.X b).privateA
  privateE := (P.X b).privateE
  probA := (P.X b).probA
  probE := (P.X b).probE
  u := b
  p := (P.X b).p
  low := (P.X b).low
  high := (P.X b).high
  measurable := measurable _ (P.X b).measurable
  localQueries := by
    apply local_queries
    have ht := (P.X b).localQueries
    rw [P.slots b] at ht
    exact ht

theorem record_eq (b : Bool) (z : Evidence.Word ι) :
    (exp P b).M.mulVec z = (P.X b).M.mulVec ((basisMap T).symm z) := by
  rw [P.matrix b]
  exact record T W.M z

theorem answer_eq (b : Bool) (z : Evidence.Word ι) :
    (exp P b).answer z = (answerEquiv T) ∘ (P.X b).answer ((basisMap T).symm z) := by
  change blockAnswer W.stage b z =
    (answerEquiv T) ∘ blockAnswer (P.X b).stage (P.X b).u ((basisMap T).symm z)
  rw [P.stage b,P.bit b]
  rw [← truth,LinearEquiv.apply_symm_apply]

theorem event_eq (b : Bool) (z : Evidence.Word ι) (j : ℕ) :
    (exp P b).G z j = (P.X b).G ((basisMap T).symm z) j := by
  unfold Observation.Experiment.G Sensors.Experiment.G
  rw [answer_eq,record_eq,P.data,LinearEquiv.apply_symm_apply]
  exact success _ _ _ _ _ _

def ledger (b : Bool) : (exp P b).Ledger where
  reads z := (P.C b).reads ((basisMap T).symm z)
  paid z := (P.C b).paid ((basisMap T).symm z)
  measurable_count z := (P.C b).measurable_count _
  measurable_paid z := (P.C b).measurable_paid _
  records z := by
    filter_upwards [(P.C b).records ((basisMap T).symm z)] with w hw
    intro j hj l H r h
    rw [answer_eq,record_eq] at h
    have hd := decode (answerEquiv T) (P.X b).P _ ((P.X b).answer ((basisMap T).symm z)) j w
      (observedBits z) h
    have he : (P.X b).data ((basisMap T).symm z) = observedBits z := by
      rw [P.data,LinearEquiv.apply_symm_apply]
    rw [← he] at hd
    have hu := hw j hj l _ r hd
    rw [charge] at hu
    exact hu

theorem terminal (b : Bool) (z : Evidence.Word ι) (w : Sample P.A P.E ι)
    (H : History (BlockAnswer ι))
    (h : Sensors.endpoint (P.C b) ((basisMap T).symm z) w H) :
    Bridge.endpoint (ledger P b) z w (hist (answerEquiv T) H) := by
  obtain ⟨hc,l,hl⟩ := h
  refine ⟨(charge _ _).trans hc,l,?_⟩
  rw [answer_eq,record_eq]
  rw [P.data,LinearEquiv.apply_symm_apply] at hl
  exact stop (answerEquiv T) (P.X b).P _ _ _ w (observedBits z) hl

end Forward


open Evidence

namespace Backward
variable {W : Workflow ι ρ m} {T : Basis W.stage} {f : Profile ι} (P : Bridge.Model (standard W T) f)

def exp (b : Bool) : Sensors.Experiment ι ρ ι P.A P.E m where
  M := W.M
  stage := W.stage
  slot := W.stage
  cover i := Finset.univ.filter fun k => W.stage k = W.stage i
  marked i := ⟨i,by simp⟩
  local_cover _ _ h := (Finset.mem_filter.mp h).2
  data z := observedBits (basisMap T z)
  reads_only x y i h := local_data T x y i (fun k hk => h k (by simp [hk]))
  P := rules (answerEquiv T).symm (P.X b).P
  privateA := (P.X b).privateA
  privateE := (P.X b).privateE
  probA := (P.X b).probA
  probE := (P.X b).probE
  u := b
  p := (P.X b).p
  low := (P.X b).low
  high := (P.X b).high
  measurable := measurable _ (P.X b).measurable
  localQueries := by
    apply local_queries
    have ht := (P.X b).localQueries
    rw [P.stage b] at ht
    exact ht

theorem record_eq (b : Bool) (z : Evidence.Word ι) :
    (exp P b).M.mulVec z = (P.X b).M.mulVec ((basisMap T) z) := by
  rw [P.matrix b]
  exact (original T W.M z).symm

theorem answer_eq (b : Bool) (z : Evidence.Word ι) :
    (exp P b).answer z = (answerEquiv T).symm ∘ (P.X b).answer ((basisMap T) z) := by
  change blockAnswer W.stage b z =
    (answerEquiv T).symm ∘ blockAnswer (P.X b).stage (P.X b).u ((basisMap T) z)
  rw [P.stage b,P.bit b]
  change _ = (answerEquiv T).symm ∘ blockAnswer W.stage b (basisMap T z)
  rw [← inverse_truth,LinearEquiv.symm_apply_apply]

theorem event_eq (b : Bool) (z : Evidence.Word ι) (j : ℕ) :
    (exp P b).G z j = (P.X b).G ((basisMap T) z) j := by
  unfold Observation.Experiment.G Sensors.Experiment.G
  rw [answer_eq,record_eq]
  exact success _ _ _ _ _ _

def ledger (b : Bool) : (exp P b).Ledger where
  reads z := (P.C b).reads ((basisMap T) z)
  paid z := (P.C b).paid ((basisMap T) z)
  measurable_count z := (P.C b).measurable_count _
  measurable_paid z := (P.C b).measurable_paid _
  records z := by
    filter_upwards [(P.C b).records ((basisMap T) z)] with w hw
    intro j hj l H r h
    rw [answer_eq,record_eq] at h
    have hd := decode (answerEquiv T).symm (P.X b).P _ ((P.X b).answer ((basisMap T) z)) j w
      (observedBits (basisMap T z)) h
    have hu := hw j hj l _ r hd
    rw [charge] at hu
    exact hu

theorem terminal (b : Bool) (z : Evidence.Word ι) (w : Sample P.A P.E ι)
    (H : History (BlockAnswer ι))
    (h : Bridge.endpoint (P.C b) ((basisMap T) z) w H) :
    Sensors.endpoint (ledger P b) z w (hist (answerEquiv T).symm H) := by
  obtain ⟨hc,l,hl⟩ := h
  refine ⟨(charge _ _).trans hc,l,?_⟩
  rw [answer_eq,record_eq]
  exact stop (answerEquiv T).symm (P.X b).P _ _ _ w (observedBits (basisMap T z)) hl

end Backward

end Coordinates

end
end PaperMath.Bridge
