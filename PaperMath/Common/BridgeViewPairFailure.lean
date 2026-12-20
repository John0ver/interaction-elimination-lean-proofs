module

public import PaperMath.Common.BridgeViewPairPosterior
public import PaperMath.Common.BridgeViewPairMeasure

/-! B.49. The second marginal of the latent experiment is exactly the actual conditional law. -/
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

variable (x y : Word ι)

/-- Correct submission before feedback, allowing an arbitrary paid transcript
and any finite number of new observations. -/
def passes (q : Word ι) (n : ℕ) (w : Stream ι) : Prop :=
  ∃ K r, (X.P.actualTrace z.1.1 (X.M.mulVec q) z.1.2 (X.answer q) j.val n
      (old X z j x) (privateReads X z j x)).evaluate (observedBits q) w =
        some (.chosen (X.answer q j.val) K r)

def failedStage : Set (Word ι × Stream ι) :=
  {u | ∃ n, passes X z j x u.1 n u.2}ᶜ

theorem failure_measurable : MeasurableSet (failedStage X z j x) := by
  have h : {u : Word ι × Stream ι | ∃ n, passes X z j x u.1 n u.2} =
      ⋃ q : Word ι, {u | u.1 = q} ∩ ⋃ n, {u | passes X z j x q n u.2} := by
    ext u
    simp
  unfold failedStage
  rw [h]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.inter ((measurableSet_singleton q).preimage measurable_fst)
  refine MeasurableSet.iUnion fun n => ?_
  exact X.P.measurable_actualTrace_test X.measurable
    (fun _ : Word ι × Stream ι => z.1.1) (fun _ => z.1.2) measurable_const measurable_const
    (X.M.mulVec q) (X.answer q) j.val (observedBits q)
    (fun c => ∃ K r, c = some (.chosen (X.answer q j.val) K r)) n
    (old X z j x) (privateReads X z j x) Prod.snd measurable_snd

theorem fails_at_root (hxy : X.answer x j.val ≠ X.answer y j.val) (w : Runs ι)
    (hc : tag X z j w.1.2 = tag X z j y)
    (hw : w ∈ (model X z j x).wrong (observedBits y) (X.answer x j.val)) :
    rightRun w ∈ failedStage X z j x := by
  let q := w.1.2
  have hv : X.answer q j.val = X.answer y j.val := (local_word X z j x hc).1
  have hA := (local_word X z j x hc.symm).2
  change ¬ ∃ n, passes X z j x q n w.2
  rintro ⟨n,H,r,hn⟩
  have ha : leave X z j x q = false := by
    unfold leave
    cases hb : X.P.expertAbandons (X.M.mulVec q) z.1.2 (old X z j x) with
    | false => rfl
    | true => cases n <;> simp [Rules.actualTrace,hb,QueryTree.evaluate] at hn
  obtain ⟨l,hl⟩ := hw.resolve_left (by change leave X z j x q ≠ true; simp [ha])
  obtain ⟨k,hk⟩ := (free_path X.P z.1.1 (old X z j x) (privateReads X z j x)
    (X.M.mulVec q) z.1.2 (X.answer q) j.val (observedBits y) (observedBits q)
    w.2 (X.answer x j.val) l (state_completed X z j x) hA).mp ⟨ha,hl⟩
  have h₁ := X.P.chosen_stable _ _ _ _ _ n (max n k) (le_max_left ..) _ _ _ _ _ _ _ hn
  have h₂ := X.P.chosen_stable _ _ _ _ _ k (max n k) (le_max_right ..) _ _ _ _ _ _ _ hk
  exact hxy ((PrefixTrace.chosen.inj (Option.some.inj (h₂.symm.trans h₁))).1.trans hv)

def err := (oneRun X z j x).real (failedStage X z j x)

/-- Project back to the original failure event at the second root.
The first draw is absent from its law. -/
theorem error_bound (hk : key X z j x = key X z j y)
    (hd : restrictRoot X.stage j x ≠ restrictRoot X.stage j y) :
    (pairedRun X z j x y).real
      ((model X z j x).wrong (observedBits y) (X.answer x j.val)) ≤ err X z j y := by
  have he : failedStage X z j x = failedStage X z j y := by
    unfold failedStage passes old privateReads
    rw [(same_state X z j y x hk).1]
  unfold err
  rw [← he,← (right_preserved X z j x y).measureReal_preimage
    (failure_measurable X z j x).nullMeasurableSet]
  unfold Measure.real
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [common_view X z j x y hk] with w hw
  exact fails_at_root X z j x y (root_ne X.stage j x y X.u hd) w hw.2.1

end PairLaw
end ViewTest

end
end PaperMath.Bridge
