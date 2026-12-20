module

public import PaperMath.Common.BridgeSingleCompare
public import PaperMath.Common.BridgeSingleCharge

/-! H.15–H.17. The original local reliability inequality, including the case of zero failure probability. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (v : Point A E ι m) (x : Word ι)

variable (i : ι) (hM : X.M = 0) (hs : Function.Bijective X.stage) (hi : X.stage i = v.2.1)
  (hb : ∀ j, stageWidth X.stage j ≤ 4) (hf : bounded X .queries v)

include hM hs hi hf

theorem success_cost :
    IntegrableOn (fun w => (N X v x w : ℝ)) (A₀ X v x) X.noise ∧
    (∫ w in A₀ X v x, (N X v x w : ℝ) ∂X.noise) ≤ 2*expected X .queries v := by
  obtain ⟨ha,hn⟩ := on_success X v x (count_finite X v x i hM hs hi hf)
  exact ⟨ha,by linarith only [hn,mean_pair X v x i hM hs hi hf,
    mean_nonneg X v (changeBit i x) i hM hs hi hf]⟩

/-- Either bit value may be used as the reference truth. In particular,
taking x identically zero gives A₀ exactly as in H.14–H.16. -/
theorem appendix_H15 (h : (realized X hb v).error ≤ 1/4) :
    lossAt X v (changeBit i x) ≤ 2*(realized X hb v).error ∧
    X.noise.real (emits X v (changeBit i x) (target X v x)) ≤ lossAt X v (changeBit i x) ∧
    (∫ w in A₀ X v x, (1/7:ℝ)^N X v x w ∂X.noise) ≤
      X.noise.real (emits X v (changeBit i x) (target X v x)) ∧
    wins X v x * Real.exp (-Real.log 7 *
        ((∫ w in A₀ X v x, (N X v x w : ℝ) ∂X.noise) / wins X v x)) ≤
      ∫ w in A₀ X v x, (1/7:ℝ)^N X v x w ∂X.noise := by
  obtain ⟨h1,h2,h3⟩ := appendix_H14 X v x i hM hs hi hb h
  refine ⟨h3,wrong_mass X v _ _ (opposite X v x i hi),transfer X v x i hi hM,?_⟩
  exact conditional_jensen (N_measurable X v x) (A₀ X v x)
    (success_cost X v x i hM hs hi hf).1
    (show 0 < wins X v x from lt_of_lt_of_le (by norm_num) (h1.trans h2))

theorem appendix_H16 (h : (realized X hb v).error ≤ 1/4) :
    0 < (realized X hb v).error ∧
    Real.log (1/(4*(realized X hb v).error)) / (4 * Real.log 7) ≤ expected X .queries v := by
  let y : Word ι := 0
  obtain ⟨_,hq,_⟩ := appendix_H14 X v y i hM hs hi hb h
  obtain ⟨h1,h2,h3,_⟩ := appendix_H15 X v y i hM hs hi hb hf h
  obtain ⟨ha,hn⟩ := success_cost X v y i hM hs hi hf
  exact Reached.appendix_H16 (N_measurable X v y) (A₀ X v y) ha hq h
    (h3.trans (h2.trans h1)) hn

theorem appendix_H17 :
    0 < (realized X hb v).error ∧
    max (Real.log (1/(4*(realized X hb v).error))) 0 / (4 * Real.log 7) ≤
      expected X .queries v := by
  by_cases h : (realized X hb v).error ≤ 1/4
  · obtain ⟨hp,hn⟩ := appendix_H16 X v i hM hs hi hb hf h
    have hq : 1 ≤ 1/(4*(realized X hb v).error) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [max_eq_left (Real.log_nonneg hq)]
    exact ⟨hp,hn⟩
  have hp : 0 < (realized X hb v).error := by linarith
  have hq : 1/(4*(realized X hb v).error) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [max_eq_right (Real.log_nonpos (by positivity) hq),zero_div]
  exact ⟨hp,EndView.nonnegative X hf⟩

omit hf in
theorem zero_error (h : (realized X hb v).error = 0) (B : ℝ) :
    ∃ k, B < level X .queries k v := by
  by_contra! hB
  have hu : bounded X .queries v := ⟨B,by rintro _ ⟨k,rfl⟩; exact hB k⟩
  exact (appendix_H17 X v i hM hs hi hb hu).1.ne' h
end Single

end
end PaperMath.Bridge
