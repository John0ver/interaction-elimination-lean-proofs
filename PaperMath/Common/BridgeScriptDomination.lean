module

public import PaperMath.Common.BridgeScriptLaw
public import PaperMath.Common.BridgeScriptDensity

/-! B.14. Domination, exact answer support and a measurable density of the entire projected successful submeasure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
  (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
  {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

variable (u : ℕ → β) (j : ℕ) (π : History β) (x : ι → Bool)
variable (t : T) (last : ℕ) (s : List SignatureEvent)

abbrev signed := joint P μA μE hp hp' u j π x (P.successWithSignature t u last x s)

include hm

theorem appendix_B14 (hj : j ≤ last) (hd : P.decodePrefix u j [] s = some π) :
    signed P μA μE hp hp' u j π x t last s ≤
      μE (compatible P π t) • forcedLaw P μA hp hp' u j π x ∧
    μE (compatible P π t) • forcedLaw P μA hp hp' u j π x ≤
      forcedLaw P μA hp hp' u j π x := by
  constructor
  · rw [← appendix_B13 P hm μA μE hp hp' u j π x t]
    apply Measure.map_mono _ (readout_measurable P hm u j π x)
    apply Measure.restrict_mono_set
    intro z hz
    obtain ⟨hc,ha,_⟩ := project P t u last j hj s π hd x
      (fun _ => false) (fun _ _ _ _ => rfl) z hz
    exact ⟨hc,ha⟩
  · apply Measure.le_iff.mpr
    intro S _
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left (by exact bot_le)
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)

omit [IsProbabilityMeasure μA] [IsProbabilityMeasure μE] in
theorem signed_support (hj : j ≤ last) (hd : P.decodePrefix u j [] s = some π) :
    ∀ᵐ r ∂signed P μA μE hp hp' u j π x t last s, r.2.value = u j := by
  apply (ae_map_iff (readout_measurable P hm u j π x).aemeasurable
    (answer_measurable (A := A) (ι := ι) (u j))).mpr
  filter_upwards [ae_restrict_mem (P.measurableSet_successWithSignature hm t u last x s)]
    with z hz
  exact (project P t u last j hj s π hd x (fun _ => false)
    (fun _ _ _ _ => rfl) z hz).2.2.1

theorem density (hj : j ≤ last) (hd : P.decodePrefix u j [] s = some π) :
    ∃ f : Record A ι β → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      (∀ z, z.2.value ≠ u j → f z = 0) ∧
      ∀ g : Record A ι β → ℝ, (∫ z, f z * g z ∂forcedLaw P μA hp hp' u j π x) =
        ∫ z, g z ∂signed P μA μE hp hp' u j π x t last s := by
  obtain ⟨h1,h2⟩ := appendix_B14 P hm μA μE hp hp' u j π x t last s hj hd
  exact bounded_density (h1.trans h2) (answer_measurable (u j))
    (signed_support P hm μA μE hp hp' u j π x t last s hj hd)

end ScriptLaw

end
end PaperMath.Bridge
