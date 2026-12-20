module

public import PaperMath.Common.BridgeViewPairShare
public import PaperMath.Common.BridgeViewPairCapture

/-! B.50–B.51. Finiteness and the weighted integral estimate for the actual charge. -/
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

variable (x y : Word ι) (hb : stageWidth X.stage j ≤ 4)

/-- Take the limit before restricting to the free-success event. A finite
view cost implies integrability of its contribution from each positive root. -/
theorem integral_charge (hk : key X z j x = key X z j y)
    (hf : (slice X z j x hb).finite) (hp : 0 < mass X z j x y) :
    IntegrableOn (fun b => (charge X z j y b:ℝ)) (good X z j y) (oneRun X z j y) ∧
    mass X z j x y * (∫ b in good X z j y, (charge X z j y b:ℝ) ∂oneRun X z j y)
      ≤ (slice X z j x hb).reads := by
  let s := slice X z j x hb
  let μ := oneRun X z j y
  let L := level X z j y
  let G := good X z j y
  let C := fun b => (charge X z j y b:ℝ)
  have hG : MeasurableSet G := (single X z j y).mf _ _
  have hC : Measurable C := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    ((single X z j y).mc (observedBits y))
  have hu (k) : (∫ b, L k b ∂μ) ≤ s.reads / mass X z j x y := by
    rw [le_div_iff₀ hp,mul_comm]
    exact count_share X z j x y hb hk hf k
  obtain ⟨ha,hi,hm⟩ := finite_limit L
    (fun k => measurable_response X z j y k _) (fun k => integrable_response X z j y k _)
    (level_nonneg X z j y) (level_mono X z j y) hu
  have hd : ∀ᵐ b ∂μ, G.indicator C b ≤ ⨆ k, L k b := by
    filter_upwards [ha,charge_captured X z j y] with b hb' h
    by_cases hg : b ∈ G
    · obtain ⟨k,hk'⟩ := h hg
      rw [Set.indicator_of_mem hg]
      exact hk'.trans (le_ciSup hb' k)
    · rw [Set.indicator_of_notMem hg]
      exact (level_nonneg X z j y 0 b).trans (le_ciSup hb' 0)
  have hci : Integrable (G.indicator C) μ := by
    apply hi.mono' (hC.indicator hG).aestronglyMeasurable
    filter_upwards [hd] with b h
    have hc0 : 0 ≤ G.indicator C b := by
      simp only [Set.indicator,C]; split <;> positivity
    rwa [Real.norm_of_nonneg hc0]
  have hu' := (integral_mono_ae hci hi hd).trans hm
  rw [integral_indicator hG,le_div_iff₀ hp,mul_comm] at hu'
  exact ⟨(integrable_indicator_iff hG).mp hci,hu'⟩

end PairLaw
end ViewTest

end
end PaperMath.Bridge
