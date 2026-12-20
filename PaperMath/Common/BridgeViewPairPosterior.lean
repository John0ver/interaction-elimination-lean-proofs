module

public import PaperMath.Common.BridgeViewPair
public import PaperMath.Common.BridgeViewPairRestart
public import PaperMath.Common.BridgeViewActualSlice

/-! B.49. The two full words have the conditional laws of the two roots. The original past and both policy tapes stay fixed. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

/-- Conditioning on the reached view and on the current root, with
no restriction on any still-compatible future coordinates. -/
def tag (x : Word ι) := (key X z j x, restrictRoot X.stage j x)

abbrev posterior (x : Word ι) := ViewTest.Opening.law (tag X z j) x

abbrev Latent (ι : Type*) := Word ι × Word ι
abbrev Runs (ι : Type*) := Latent ι × Stream ι

variable (x y : Word ι)

abbrev joint := (posterior X z j x).prod (posterior X z j y)
abbrev pairedRun := base (joint X z j x y) X.nonnegative X.le_one
abbrev oneRun := base (posterior X z j x) X.nonnegative X.le_one

def leftRun (w : Runs ι) : Word ι × Stream ι := (w.1.1,w.2)
def rightRun (w : Runs ι) : Word ι × Stream ι := (w.1.2,w.2)

theorem left_preserved :
    MeasurePreserving leftRun (pairedRun X z j x y) (oneRun X z j x) :=
  measurePreserving_fst.prod (MeasurePreserving.id _)

theorem right_preserved :
    MeasurePreserving rightRun (pairedRun X z j x y) (oneRun X z j y) :=
  measurePreserving_snd.prod (MeasurePreserving.id _)

theorem common_view (hk : key X z j x = key X z j y) :
    ∀ᵐ w ∂pairedRun X z j x y, tag X z j w.1.1 = tag X z j x ∧
      tag X z j w.1.2 = tag X z j y ∧
      state X z j w.1.1 = state X z j x ∧ state X z j w.1.2 = state X z j x := by
  have ha : MeasurePreserving Prod.fst (oneRun X z j x) (posterior X z j x) :=
    measurePreserving_fst
  have hb : MeasurePreserving Prod.fst (oneRun X z j y) (posterior X z j y) :=
    measurePreserving_fst
  have h₁ := ha.comp (left_preserved X z j x y)
  have h₂ := hb.comp (right_preserved X z j x y)
  filter_upwards [h₁.quasiMeasurePreserving.ae (supported (tag X z j) x),
    h₂.quasiMeasurePreserving.ae (supported (tag X z j) y)] with w ha hb
  exact ⟨ha,hb,(same_state X z j x _ (congrArg Prod.fst ha)).1,
    (same_state X z j x _ ((congrArg Prod.fst hb).trans hk.symm)).1⟩

abbrev old := (state X z j x).1
abbrev privateReads := (state X z j x).2

def leave (w : Word ι) :=
  X.P.expertAbandons (X.M.mulVec w) z.1.2 (old X z j x)

/-- The expert may abandon differently for each of the two latent words. -/
def model : Pair ι (BlockAnswer ι) (Latent ι) where
  S := start X.P z.1.1 (old X z j x) (privateReads X z j x)
  left w := leave X z j x w.1
  right w := leave X z j x w.2
  ml := (measurable_of_countable (leave X z j x)).comp measurable_fst
  mr := (measurable_of_countable (leave X z j x)).comp measurable_snd

theorem local_word {q r : Word ι} (h : tag X z j q = tag X z j r) :
    X.answer q j.val = X.answer r j.val ∧
    ∀ i, X.P.allowed (old X z j x) i = true → observedBits q i = observedBits r i := by
  have hc : ∀ i, (X.stage i).val = j.val → q i = r i := fun i hi =>
    congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  have hH := state_completed X z j x
  refine ⟨(blockAnswer_eq_iff X.stage X.u q r j.val).mpr hc,?_⟩
  intro i hi
  have he : (X.stage i).val = completed (old X z j x) := X.localQueries _ _ hi
  simp [observedBits,hc i (he.trans hH)]

end PairLaw
end ViewTest

end
end PaperMath.Bridge
