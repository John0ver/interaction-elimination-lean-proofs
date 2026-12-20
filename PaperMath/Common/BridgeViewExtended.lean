module

public import PaperMath.Common.BridgeViewAllLower

/-! B.51. The expected actual number of observations, with zero error interpreted in the extended reals. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ViewTest.Opening.EndView

open scoped ENNReal
open Observation Observation.Experiment
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (hb : ∀ j, stageWidth X.stage j ≤ 4) (v : Point A E ι m)

/-- The paid-stage quantity is a probability even before any finiteness
condition on the expected number of observations is imposed. -/
theorem paid_bounded : bounded X .paid v := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  let F : Fin m → Pay ι 1 := fun j =>
    { g := (capped X .paid k j).g
      bounds := fun q => by
        refine ⟨((capped X .paid k j).bounds q).1,(min_le_left _ _).trans ?_⟩
        change bitStage q.1 j ≤ 1
        unfold bitStage
        split <;> norm_num }
  exact (view_bounds X F k v).2

/-- Extended conditional expectation on all outcomes, including failures.
The monotone cutoffs cap the charge and the horizon simultaneously. -/
def meanQueries : ℝ≥0∞ := ⨆ k, ENNReal.ofReal (level X .queries k v)

theorem meanQueries_finite (h : meanQueries X v ≠ ∞) :
    bounded X .queries v ∧ expected X .queries v = (meanQueries X v).toReal := by
  have hs (k) : level X .queries k v ≤ (meanQueries X v).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).mp (le_iSup (fun n => ENNReal.ofReal
      (level X .queries n v)) k)
  have hf : bounded X .queries v := by
    refine ⟨(meanQueries X v).toReal,?_⟩
    rintro _ ⟨k,rfl⟩
    exact hs k
  refine ⟨hf,le_antisymm (ciSup_le hs) ?_⟩
  have hu : meanQueries X v ≤ ENNReal.ofReal (expected X .queries v) :=
    iSup_le fun k => ENNReal.ofReal_le_ofReal (le_ciSup hf k)
  have hnn : 0 ≤ expected X .queries v := nonnegative X (v := v) (d := .queries) hf
  simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

/-- B.51 in the extended sense. No finite conditional mean is assumed. -/
theorem appendix_B51_extended
    (hh : 1/2 ≤ (realized X hb v).entropy)
    (hs : expected X .paid v + (realized X hb v).error ≤ (1/1024)/2) :
    (if (realized X hb v).error = 0 then ∞ else
       ENNReal.ofReal (Real.log ((1/1024)/(2*(realized X hb v).error))/(32*Real.log 7)))
      ≤ meanQueries X v := by
  by_cases h : meanQueries X v = ∞
  · rw [h]; exact le_top
  obtain ⟨hf,he⟩ := meanQueries_finite X v h
  obtain ⟨hp,hl⟩ := appendix_B51 X hb v (paid_bounded X v) hf hh hs
  rw [ite_eq_right hp.ne']
  exact (ENNReal.ofReal_le_iff_le_toReal h).mpr (hl.trans_eq he)

/-- The zero-error case of B.51 refers to the full conditional mean. -/
theorem zero_view
    (hh : 1/2 ≤ (realized X hb v).entropy) (ha : expected X .paid v ≤ (1/1024)/2)
    (he : (realized X hb v).error = 0) : meanQueries X v = ∞ := by
  have h := appendix_B51_extended X hb v hh (by rwa [he,add_zero])
  rw [ite_eq_left he] at h
  exact top_unique h

end ViewTest.Opening.EndView

end
end PaperMath.Bridge
