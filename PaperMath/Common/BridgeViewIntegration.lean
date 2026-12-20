module

public import PaperMath.Common.BridgeViewValues

/-! B.51–B.56, including the infinite count alternative when the conditional failure probability vanishes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} {Ω : Type*} [MeasurableSpace Ω]

/-- At zero error, a good slice must have unbounded observation means. -/
theorem zero_error (s : Slice X Ω) (hh : 1/2 ≤ s.entropy)
    (ha : s.paid ≤ (1/1024)/2) (he : s.error = 0) :
    ∀ M : ℝ, ∃ k, M < ∫ w, s.count k w ∂s.μ := by
  intro M
  by_contra! h
  have hf : s.finite := by
    refine ⟨M,?_⟩
    rintro _ ⟨k,rfl⟩
    exact h k
  exact (s.local_bound hf hh (by linarith)).1.ne' he

/-- Integrate the local test. The expense functions below are computed
from the continuation on each slice. Only the aggregate budgets of B.46
and B.52 and the price inequalities are used to pass from views to fees. -/
theorem integrate {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsFiniteMeasure μ]
    (S : V → Slice X Ω) {R K B w γ δ : ℝ}
    (hf : ∀ᵐ v ∂μ, (S v).finite)
    (hh : Integrable (fun v => (S v).entropy) μ)
    (ha : Integrable (fun v => (S v).paid) μ)
    (he : Integrable (fun v => (S v).error) μ)
    (hn : Integrable (fun v => (S v).reads) μ)
    (hG : MeasurableSet (View.good (fun v => (S v).entropy) (fun v => (S v).paid)
      (fun v => (S v).error)))
    (ht : μ.real Set.univ ≤ R)
    (hS : (1-δ)*R - 2*B - 2 ≤ ∫ v, (S v).entropy ∂μ)
    (hA : (∫ v, (S v).paid ∂μ) ≤ B) (hE : (∫ v, (S v).error ∂μ) ≤ δ)
    (hR : 16 ≤ R) (hd : 0 < δ) (hL : 8 * Real.log (R+1) ≤ Real.log (1/δ))
    (hw : 0 < w) (hg : 0 < γ) (hp : γ/2 ≤ w * Real.log (1/δ))
    (hKB : γ * B ≤ K) (hKN : w * (∫ v, (S v).reads ∂μ) ≤ K) :
    γ * R / 2^17 ≤ K := by
  refine View.appendix_B56 hh ha he hn hG
    (Eventually.of_forall fun v => (S v).entropy_le)
    (Eventually.of_forall fun v => (S v).paid_nn)
    (Eventually.of_forall fun v => (S v).error_nn)
    (hf.mono fun v hv => (S v).reads_nn hv)
    ht hS hA hE ?_ hR hd hL hw hg hp hKB hKN
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_mem hG] with v hv hg'
  exact (S v).local_bound hv hg'.1 hg'.2

end ViewTest

end
end PaperMath.Bridge
