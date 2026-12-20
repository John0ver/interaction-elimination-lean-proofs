module

public import PaperMath.Common.BridgeViewPairResponse
public import PaperMath.Common.BridgeViewPairMass

/-! B.48–B.51. Compare finite successes with the full free-success and failure events. -/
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

variable (x y : Word ι) (k : ℕ)

abbrev unpaidF (w : Word ι) : Result ι → ℝ :=
  free (X.answer w j.val) (old X z j x)
abbrev successF (w : Word ι) : Result ι → ℝ := correct (X.answer w j.val)
abbrev countF (w : Word ι) : Result ι → ℝ :=
  used (X.blockMask j) (X.answer w j.val) (old X z j x)

/-- A free success at any finite horizon contributes to the full event. -/
theorem free_level :
    (∫ b, response X z j x k (unpaidF X z j x) b ∂oneRun X z j x) ≤ qA X z j x := by
  have hm : MeasurableSet (good X z j x) := (single X z j x).mf _ _
  unfold qA
  rw [← integral_indicator_one hm]
  apply integral_mono_ae (integrable_response X z j x k _) ((integrable_const _).indicator hm)
  filter_upwards [actual_free X z j x] with b h
  have hz : 0 ≤ (good X z j x).indicator (fun _ => (1:ℝ)) b := by
    simp only [Set.indicator]; split <;> norm_num
  simp only [response,value,unpaidF]
  cases ht : (X.P.actualTrace z.1.1 (X.M.mulVec b.1) z.1.2 (X.answer b.1) j.val k
      (old X z j x) (privateReads X z j x)).evaluate (observedBits b.1) b.2 with
  | none => exact hz
  | some r =>
    cases r with
    | pending => exact hz
    | chosen u H r =>
      rw [free]
      split
      · rename_i h₁
        rw [h₁.1,h₁.2] at ht
        rw [Set.indicator_of_mem (h.1.mpr ⟨k,r,ht⟩)]
        exact le_rfl
      · exact hz

/-- Failure at the second root rules out every finite correct submission,
including all those for which a payment occurred. -/
theorem failure_level :
    err X z j x ≤ 1 - ∫ b, response X z j x k (successF X j) b ∂oneRun X z j x := by
  have hm := failure_measurable X z j x
  have hi := integrable_response X z j x k (successF X j)
  have h : (∫ b, (failedStage X z j x).indicator (fun _ => (1:ℝ)) b ∂oneRun X z j x) ≤
      ∫ b, 1 - response X z j x k (successF X j) b ∂oneRun X z j x := by
    apply integral_mono_ae ((integrable_const _).indicator hm) ((integrable_const _).sub hi)
    apply Eventually.of_forall
    intro b
    have h1 : (failedStage X z j x).indicator (fun _ => (1:ℝ)) b ≤ 1 := by
      simp only [Set.indicator]; split <;> norm_num
    simp only [Pi.sub_apply,response,value,successF]
    cases ht : (X.P.actualTrace z.1.1 (X.M.mulVec b.1) z.1.2 (X.answer b.1) j.val k
        (old X z j x) (privateReads X z j x)).evaluate (observedBits b.1) b.2 with
    | none => simpa only [correct,sub_zero] using h1
    | some r =>
      cases r with
      | pending => simpa only [correct,sub_zero] using h1
      | chosen u H r =>
        rw [correct]
        split
        · rename_i hv
          rw [hv] at ht
          have hs : b ∉ failedStage X z j x := fun hf => hf ⟨k,H,r,ht⟩
          rw [Set.indicator_of_notMem hs,sub_self]
        · rwa [sub_zero]
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,integral_sub (integrable_const _) hi,
    integral_const,probReal_univ,one_smul] at h
  exact h

end PairLaw
end ViewTest

end
end PaperMath.Bridge
