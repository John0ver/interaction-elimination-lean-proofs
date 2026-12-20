module

public import PaperMath.Common.BridgeViewPairPosterior

/-! B.49. The unpaid event, its charge and its integral recovered on the first marginal. -/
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

/-- On the first marginal alone, the event and the count do not know the
second latent word. -/
def single : Pair ι (BlockAnswer ι) (Word ι) where
  S := (model X z j x).S
  left := leave X z j x
  right := leave X z j x
  ml := measurable_of_countable _
  mr := measurable_of_countable _

abbrev good := (single X z j x).freeSet (observedBits x) (X.answer x j.val)
abbrev charge := (single X z j x).calls (observedBits x)

abbrev submitted (w : Word ι × Stream ι) (v : BlockAnswer ι) (r : Reads ι) :=
  ∃ n, (X.P.actualTrace z.1.1 (X.M.mulVec w.1) z.1.2 (X.answer w.1) j.val n
    (old X z j x) (privateReads X z j x)).evaluate (observedBits w.1) w.2 =
      some (.chosen v (old X z j x) (privateReads X z j x ++ r))

theorem actual_submission (w : Word ι × Stream ι) (h : tag X z j w.1 = tag X z j x)
    (v : BlockAnswer ι) (r : Reads ι) :
    leave X z j x w.1 = false ∧
      (single X z j x).S.trace (observedBits x) w.2 = some ⟨some v,r⟩ ↔
      submitted X z j x w v r :=
  free_path X.P z.1.1 (old X z j x) (privateReads X z j x) (X.M.mulVec w.1)
    z.1.2 (X.answer w.1) j.val (observedBits x) (observedBits w.1)
    w.2 v r (state_completed X z j x) (local_word X z j x h.symm).2

/-- The actual correct submission with unchanged history is exactly Aₐ;
the length added to the private list gives Nⱼ there. -/
theorem identification :
    ∀ᵐ w ∂oneRun X z j x,
      (w ∈ good X z j x ↔ ∃ r, submitted X z j x w (X.answer w.1 j.val) r) ∧
      ∀ r, submitted X z j x w (X.answer w.1 j.val) r →
        charge X z j x w = r.length ∧
        charge X z j x w = (privateReads X z j x ++ r).length - (privateReads X z j x).length := by
  have ht : MeasurePreserving Prod.fst (oneRun X z j x) (posterior X z j x) :=
    measurePreserving_fst
  filter_upwards [ht.quasiMeasurePreserving.ae (supported (tag X z j) x)] with w h
  have hb := (local_word X z j x h).1
  rw [hb]
  constructor
  · constructor
    · rintro ⟨ha,r,hr⟩
      exact ⟨r,(actual_submission X z j x w h _ r).mp ⟨ha,hr⟩⟩
    · rintro ⟨r,hr⟩
      obtain ⟨ha,hg⟩ := (actual_submission X z j x w h _ r).mpr hr
      exact ⟨ha,r,hg⟩
  · intro r hr
    have hg := ((actual_submission X z j x w h _ r).mpr hr).2
    simp [charge,Pair.calls,hg]

theorem joint_free :
    (model X z j x).freeSet (observedBits x) (X.answer x j.val) =
      leftRun ⁻¹' good X z j x := rfl

theorem same_mass :
    (pairedRun X z j x y).real ((model X z j x).freeSet (observedBits x) (X.answer x j.val)) =
      (oneRun X z j x).real (good X z j x) :=
  (left_preserved X z j x y).measureReal_preimage ((single X z j x).mf _ _).nullMeasurableSet

/-- All measurable functions of the actual charge, including its discount
and its mean, have the first marginal law. -/
theorem same_integral (g : ℕ → ℝ) :
    (∫ w in (model X z j x).freeSet (observedBits x) (X.answer x j.val),
      g ((model X z j x).calls (observedBits x) w) ∂pairedRun X z j x y) =
    (∫ w in good X z j x, g (charge X z j x w) ∂oneRun X z j x) := by
  have ht := left_preserved X z j x y
  have hg := (single X z j x).mf (observedBits x) (X.answer x j.val)
  let f := (good X z j x).indicator (fun w => g (charge X z j x w))
  have hm : Measurable f := ((measurable_of_countable g).comp
    ((single X z j x).mc (observedBits x))).indicator hg
  rw [← integral_indicator ((model X z j x).mf _ _),← integral_indicator hg]
  have h := integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable
    (μ := pairedRun X z j x y)
  rw [ht.map_eq] at h
  apply Eq.trans _ h.symm
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  rw [joint_free]
  by_cases hw : leftRun w ∈ good X z j x
  · rw [Set.indicator_of_mem (show w ∈ leftRun ⁻¹' good X z j x from hw)]
    exact (Set.indicator_of_mem hw (fun t => g (charge X z j x t))).symm
  · simp [f,hw]

end PairLaw
end ViewTest

end
end PaperMath.Bridge
