module

public import PaperMath.Common.BridgeLabelSupport

/-! E.2. Each counted response in the stopped prefix occurs in the full successful observation list. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

open scoped _root_.PaperMath.Bridge.Dual
variable (j : Fin m) (C : X.Ledger) (D : ι → Bool)

theorem count_le :
    ∀ᵐ z ∂X.μ, z ∈ X.G x j.val →
      Dual.stoppedCount D (record X x y j x z) ≤
        ∑ i ∈ Finset.univ.filter (fun i => D i = true), C.queries x z i := by
  filter_upwards [C.records x] with z hz
  intro hg
  obtain ⟨n,H,o,hn,_⟩ := X.P.successTrace_witness _ _ _ _ z hg
  obtain ⟨L,s,ht,hpre,_⟩ := success_prefix X.P z.1.1 (X.M.mulVec x) z.1.2
    (X.answer x) j.val n [] [] (observedBits x) z.2 (X.M.mulVec y) hn
  have h := (record_iff X x y j x z L s).mpr ⟨n,ht⟩
  obtain ⟨l,hl⟩ := hpre.trans (hz j.val (by omega) n H o hn).1
  rw [Dual.stoppedCount,h]
  change tally D s ≤ ∑ i ∈ Finset.univ.filter (fun i => D i = true), countAt i (C.reads x z)
  rw [← tally_eq_sum,← hl]
  simp [tally,List.countP_append]

theorem integrated_count :
    (∫ z in X.G x j.val, (1/7:ℝ) ^
      (∑ i ∈ Finset.univ.filter (fun i => D i = true), C.queries x z i) ∂X.μ) ≤
      ∫ z in X.G x j.val, Dual.attenuation D (record X x y j x z) ∂X.μ := by
  have hm := (Dual.attenuation_measurable D).comp (record_measurable X x y j x)
  have hi : Integrable (fun z => Dual.attenuation D (record X x y j x z)) X.μ := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [Function.comp_apply,Dual.attenuation]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hi.integrableOn
  filter_upwards [ae_restrict_mem (X.measurable_G x j.val),
    ae_restrict_of_ae (count_le X x y j C D)] with z hz hc
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hc hz)

end EqualLabels

end
end PaperMath.Bridge
