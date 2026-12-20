module

public import PaperMath.Common.BridgeEvidenceLaws

/-! Transport both private-bit policies, their exact linear descriptions, actual costs and public stopping leaves in both directions. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Coordinates

open Evidence
namespace Forward
variable {W : Workflow ι ρ m} {T : Basis W.stage} {f : Profile ι} (P : Raw W T f)

def model : Bridge.Model (standard W T) (fun z => f ((basisMap T).symm z)) where
  A := P.A
  E := P.E
  X := exp P
  matrix _ := rfl
  stage _ := rfl
  noise := P.noise
  bit _ := rfl
  parser b := by simp only [exp,rules,P.parser b]
  allowed b := by simp only [exp,rules,P.allowed b]
  expert b := by simp only [exp,rules,P.expert b]
  abandonment b := by simp only [exp,rules,P.abandonment b]
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable b z := by
    rw [event_eq]
    exact P.reliable b _
  C := ledger P
  ends b z := by
    filter_upwards [P.ends b ((basisMap T).symm z)] with w hw
    obtain ⟨H,hH⟩ := hw
    exact ⟨_,terminal P b z w H hH⟩
  integrable b z := P.integrable b _
  actual b z := P.actual b _

theorem timing {q : List Bool → Prop} (h : P.initialAt q) : (model P).initialAt q :=
  fun b a _ r => Coordinates.initial (answerEquiv T) (P.X b).P (fun K => h b a K r)

variable (D : P.Linear)

theorem labels (b : Bool) : (exp P b).LabelBits (reform T D.S) := by
  intro y z hyz a H
  rw [record,record] at hyz
  rw [record_eq,record_eq]
  exact D.labels b _ _ hyz a (hist (answerEquiv T).symm H)

def code (b : Bool) : Observation.Experiment.InitialEncoding (ledger P b) (reform T D.S) where
  emit t z := (D.code b).emit t ((basisMap T).symm z)
  decode := (D.code b).decode
  leaf := (D.code b).leaf
  firstLeaf t z r h := (D.code b).firstLeaf t _ r h
  lossless t z r h := ((D.code b).lossless t _ r h).trans (record T D.S z).symm
  normal z := (D.code b).normal _
  success z := by
    rw [event_eq]
    exact (D.code b).success _
  charged z := (D.code b).charged _

def linear : (model P).Linear where
  index := D.index
  finite := D.finite
  S := reform T D.S
  legal := (Evidence.legal T W.M D.S).mpr D.legal
  labels := labels P D
  code := code P D
  phase b := timing P (D.phase b)
  emitted b z := by
    filter_upwards [D.emitted b ((basisMap T).symm z)] with w hw
    obtain ⟨H,hH,hq⟩ := hw
    refine ⟨_,terminal P b z w H hH,?_⟩
    rw [paid]
    exact hq

end Forward


open Evidence
namespace Backward
variable {W : Workflow ι ρ m} {T : Basis W.stage} {f : Profile ι} (P : Bridge.Model (standard W T) f)

def model : Raw W T (fun z => f ((basisMap T) z)) where
  A := P.A
  E := P.E
  X := exp P
  matrix _ := rfl
  stage _ := rfl
  slots _ := rfl
  data _ _ := rfl
  noise := P.noise
  bit _ := rfl
  parser b := by simp only [exp,rules,P.parser b]
  allowed b := by simp only [exp,rules,P.allowed b]
  expert b := by simp only [exp,rules,P.expert b]
  abandonment b := by simp only [exp,rules,P.abandonment b]
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable b z := by
    rw [event_eq]
    exact P.reliable b _
  C := ledger P
  ends b z := by
    filter_upwards [P.ends b ((basisMap T) z)] with w hw
    obtain ⟨H,hH⟩ := hw
    exact ⟨_,terminal P b z w H hH⟩
  integrable b z := P.integrable b _
  actual b z := P.actual b _

theorem timing {q : List Bool → Prop} (h : P.initialAt q) : (model P).initialAt q :=
  fun b a _ r => Coordinates.initial (answerEquiv T).symm (P.X b).P (fun K => h b a K r)

variable (D : P.Linear)

theorem labels (b : Bool) : (exp P b).LabelBits (inverseMatrix T D.S) := by
  intro y z hyz a H
  rw [inverse_record,inverse_record] at hyz
  rw [record_eq,record_eq]
  exact D.labels b _ _ hyz a (hist (answerEquiv T) H)

def code (b : Bool) : Sensors.Experiment.InitialEncoding (ledger P b) (inverseMatrix T D.S) where
  emit t z := (D.code b).emit t ((basisMap T) z)
  decode := (D.code b).decode
  leaf := (D.code b).leaf
  firstLeaf t z r h := (D.code b).firstLeaf t _ r h
  lossless t z r h := ((D.code b).lossless t _ r h).trans (inverse_record T D.S z).symm
  normal z := (D.code b).normal _
  success z := by
    rw [event_eq]
    exact (D.code b).success _
  charged z := (D.code b).charged _

def linear : (model P).Linear where
  index := D.index
  finite := D.finite
  S := inverseMatrix T D.S
  legal := inverse_legal T W.M D.S D.legal
  labels := labels P D
  code := code P D
  phase b := timing P (D.phase b)
  emitted b z := by
    filter_upwards [D.emitted b ((basisMap T) z)] with w hw
    obtain ⟨H,hH,hq⟩ := hw
    refine ⟨_,terminal P b z w H hH,?_⟩
    rw [paid]
    exact hq

end Backward

end Coordinates

end
end PaperMath.Bridge
