module

public import PaperMath.Common.BridgeBeforeEvent

/-! B.2. Both ways to reach the projected support imply failure in the other world. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Before

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

theorem excludes_success (hd : X.answer x 0 ≠ X.answer y 0)
    (z : Sample A E ι) (hz : z ∈ domain X x y y)
    (hs : view X x y y z ∈ supportSet X x y) : z ∉ X.G y (m-1) := by
  intro h
  obtain ⟨n,H,r,hn,_⟩ := X.P.successTrace_witness _ _ 0 _ z
    (X.P.success_subset_earlier _ _ (m-1) 0 (Nat.zero_le _) _ h)
  have hv : X.P.expertAbandons (X.M.mulVec y) z.1.2 [] = false := by
    cases he : X.P.expertAbandons (X.M.mulVec y) z.1.2 [] with
    | false => rfl
    | true => cases n <;>
        simp [Rules.finiteTrace,Rules.actualTrace,he,QueryTree.evaluate] at hn
  have ht : X.P.expertAbandons (X.M.mulVec x) z.1.2 [] = false := hs.1
  have hb : (view X x y y z).2.value = some (X.answer x 0) :=
    hs.2.resolve_left (by change X.P.expertAbandons (X.M.mulVec y) z.1.2 [] ≠ true; simp [hv])
  have hh : reach X.P (X.M.mulVec x) (X.M.mulVec y) (observedBits y) z =
      some (view X x y y z).2 := by
    unfold view point Q reach
    cases he : chosen (first X.P (X.M.mulVec x) (X.M.mulVec y)) (fun _ => none) 0 []
        (observedBits y) z with
    | none => exact (hz he).elim
    | some r => rfl
  have hk : (view X x y y z).2 =
      ⟨some (X.answer x 0),(view X x y y z).2.reads⟩ := by rw [← hb]
  rw [hk] at hh
  obtain ⟨l,hl⟩ := (original X.P (X.M.mulVec x) (X.M.mulVec y) (X.M.mulVec y)
    z.1.1 z.1.2 (X.answer y) (observedBits y) z.2 _ _ ht hv hv).mp hh
  have h₁ := X.P.chosen_stable z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) 0 n (max n l)
    (le_max_left ..) [] [] z.2 (observedBits y) _ _ _ hn
  have h₂ := X.P.chosen_stable z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) 0 l (max n l)
    (le_max_right ..) [] [] z.2 (observedBits y) _ _ _ hl
  exact hd (PrefixTrace.chosen.inj (Option.some.inj (h₂.symm.trans h₁))).1

theorem failure (hd : X.answer x 0 ≠ X.answer y 0)
    (f : StopRecord A E ι → ℝ) (hb : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hz : ∀ r, r ∉ supportSet X x y → f r = 0) :
    (∫ r, f r ∂stopLaw X x y y) ≤ X.μ.real (X.G y (m-1))ᶜ := by
  have hS := support_measurable X x y
  have hi : (∫ r, f r ∂stopLaw X x y y) ≤ (stopLaw X x y y).real (supportSet X x y) := by
    rw [← integral_indicator_one hS]
    apply integral_mono_of_nonneg (Eventually.of_forall fun r => (hb r).1)
      ((integrable_const (1:ℝ)).indicator hS)
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ supportSet X x y
    · rw [Set.indicator_of_mem h]
      exact (hb r).2
    · rw [Set.indicator_of_notMem h,hz r h]
  apply hi.trans
  change ((X.μ.restrict (domain X x y y)).map (view X x y y)).real _ ≤ _
  rw [Measure.real,Measure.map_apply (view_measurable X x y y) hS,
    Measure.restrict_apply ((view_measurable X x y y) hS)]
  refine measureReal_mono ?_
  rintro z ⟨hz',ha⟩
  exact excludes_success X x y hd z ha hz'

end Before

end
end PaperMath.Bridge
