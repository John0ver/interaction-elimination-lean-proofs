module

public import PaperMath.Common.BridgeViewMeasure

/-! Pass from finite observation counts to their limit on the space of reached stages. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

open scoped ENNReal

/-- A uniform integral bound on nonnegative increasing horizons implies
almost sure finiteness. No integrability of the limit is assumed. -/
theorem finite_limit {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (f : ℕ → V → ℝ) {B : ℝ} (hm : ∀ k, Measurable (f k))
    (hi : ∀ k, Integrable (f k) μ) (hz : ∀ k v, 0 ≤ f k v)
    (h : ∀ v, Monotone fun k => f k v)
    (hb : ∀ k, (∫ v, f k v ∂μ) ≤ B) :
    (∀ᵐ v ∂μ, BddAbove (Set.range fun k => f k v)) ∧
    Integrable (fun v => ⨆ k, f k v) μ ∧ (∫ v, ⨆ k, f k v ∂μ) ≤ B := by
  let g := fun k v => ENNReal.ofReal (f k v)
  let G := fun v => ⨆ k, g k v
  have hg (k) : Measurable (g k) := (hm k).ennreal_ofReal
  have hG : Measurable G := Measurable.iSup hg
  have hB : 0 ≤ B := (integral_nonneg (hz 0)).trans (hb 0)
  have hb' : ∫⁻ v, G v ∂μ ≤ ENNReal.ofReal B := by
    unfold G
    rw [lintegral_iSup hg fun _ _ hkl v => ENNReal.ofReal_le_ofReal (h v hkl)]
    apply iSup_le
    intro k
    have ha : 0 ≤ᵐ[μ] f k := Eventually.of_forall (hz k)
    have ht := ((hasFiniteIntegral_iff_ofReal ha).mp (hi k).hasFiniteIntegral).ne
    apply (ENNReal.le_ofReal_iff_toReal_le ht hB).mpr
    exact (integral_eq_lintegral_of_nonneg_ae ha (hi k).aestronglyMeasurable).ge.trans (hb k)
  have hf := ae_lt_top hG (lt_of_le_of_lt hb' ENNReal.ofReal_lt_top).ne
  have hd : ∀ᵐ v ∂μ, ∀ k, f k v ≤ (G v).toReal := by
    filter_upwards [hf] with v hv
    intro k
    exact (ENNReal.toReal_ofReal (hz k v)).ge.trans
      (ENNReal.toReal_mono hv.ne (le_iSup (fun n => g n v) k))
  have hf' : ∀ᵐ v ∂μ, BddAbove (Set.range fun k => f k v) := by
    filter_upwards [hd] with v hv
    exact ⟨_,by rintro _ ⟨k,rfl⟩; exact hv k⟩
  have h0 : 0 ≤ᵐ[μ] fun v => ⨆ k, f k v :=
    hf'.mono fun v hv => (hz 0 v).trans (le_ciSup hv 0)
  have hle : (∫⁻ v, ENNReal.ofReal (⨆ k, f k v) ∂μ) ≤ ENNReal.ofReal B := by
    apply le_trans _ hb'
    apply lintegral_mono_ae
    filter_upwards [hd,hf] with v hv hv'
    apply le_trans (ENNReal.ofReal_le_ofReal (ciSup_le hv))
    rw [ENNReal.ofReal_toReal hv'.ne]
  have hmeas := (Measurable.iSup hm).aestronglyMeasurable (μ := μ)
  refine ⟨hf',⟨hmeas,(hasFiniteIntegral_iff_ofReal h0).mpr
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

end ViewTest

end
end PaperMath.Bridge
