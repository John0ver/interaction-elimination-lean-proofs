module

public import PaperMath.Common.ObservationLedger

/-! Proposition I.1. An unrestricted change of world in a single blind
coordinate. The comparison and the price-free expected count apply to
any stage of the experiment, in particular the one-block case. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open Transcript.Protocol
open scoped Classical ENNReal
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

def ReadsOnly (M : Matrix ρ ι (ZMod 2)) (S : Finset ι) : Prop :=
  ∀ x y : ι → ZMod 2, (∀ i ∈ S, x i = y i) → M.mulVec x = M.mulVec y

def perMissing (δ : ℝ) : ℝ :=
  (1-δ) / Real.log 7 * Real.log ((1-δ)/δ)

theorem missing_lower {δ q : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) (hq : 1-δ ≤ q) :
    perMissing δ ≤ q / Real.log 7 * Real.log (q/δ) := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h1 : 1 ≤ (1-δ)/δ := (le_div_iff₀ hd).mpr (by linarith)
  have h2 : 0 < q := by linarith
  exact mul_le_mul (div_le_div_of_nonneg_right hq h7.le)
    (Real.log_le_log (zero_lt_one.trans_le h1) (div_le_div_of_nonneg_right hq hd.le))
    (Real.log_nonneg h1) (by positivity)

namespace Experiment
variable (X : Experiment ι ρ A E m) {δ : ℝ} {S : Finset ι}

theorem flip_comparison (hS : ReadsOnly X.M S) (hr : X.Reliable δ)
    (x : ι → ZMod 2) {i : ι} (hi : i ∉ S) :
    (∫ z in X.G x (m-1), (1/7 : ℝ) ^ X.calls x (m-1) z i ∂X.μ) ≤ δ := by
  let y := x + Pi.single i (1 : ZMod 2)
  have hs (k : ι) (hk : k ≠ i) : x k = y k := by
    simp [y,Pi.single_eq_of_ne hk]
  have hn : x i ≠ y i := by simp [y]
  have he := hS x y fun k hk => hs k (by rintro rfl; contradiction)
  have hp : ∀ k, (X.stage k).val < (X.stage i).val → x k = y k := by
    intro k hk
    exact hs k (by rintro rfl; exact lt_irrefl _ hk)
  have h := X.comparison X.M X.full_record_bits hr x y (X.stage i) (m-1) (by omega)
    he hp ⟨i,rfl,hn⟩
  have hu : Finset.univ.filter (fun k => (X.stage k).val = (X.stage i).val ∧ x k ≠ y k)
      = {i} := by
    ext k
    by_cases hk : k = i
    · simp [hk,hn]
    · simp [hk,hs k hk]
  simpa only [hu,Finset.sum_singleton] using h

namespace Ledger
variable {X} (C : X.Ledger)

theorem ratio_bound (hS : ReadsOnly X.M S) (hr : X.Reliable δ)
    (x : ι → ZMod 2) {i : ι} (hi : i ∉ S) :
    (∫ z in X.G x (m-1), (1/7 : ℝ) ^ C.queries x z i ∂X.μ) ≤ δ := by
  refine le_trans ?_ (X.flip_comparison hS hr x hi)
  apply integral_mono_ae (count_integrable (C.measurable_count x i))
    (count_integrable (X.measurable_calls x (m-1) i))
  filter_upwards [ae_restrict_of_ae (C.prefix_le x (m-1) le_rfl i)] with z hz
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.cast_le.mp hz)

theorem appendix_I2 (hS : ReadsOnly X.M S) (hd : 0 < δ) (hd' : δ < 1/2) (hr : X.Reliable δ)
    (x : ι → ZMod 2) {i : ι} (hi : i ∉ S)
    (hf : Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    let G := X.G x (m-1)
    let q := X.μ.real G
    (∫ z in G, (1/7 : ℝ) ^ C.queries x z i ∂X.μ) ≤ δ ∧
    q * Real.exp (-(Real.log 7) * ((∫ z in G, (C.queries x z i : ℝ) ∂X.μ) / q)) ≤
      ∫ z in G, (1/7 : ℝ) ^ C.queries x z i ∂X.μ := by
  have hq := X.success_mass hr x (m-1) le_rfl
  exact ⟨C.ratio_bound hS hr x hi, conditional_jensen (C.measurable_count x i) _
    hf.integrableOn (by linarith)⟩

theorem appendix_I3 (hS : ReadsOnly X.M S) (hd : 0 < δ) (hd' : δ < 1/2) (hr : X.Reliable δ)
    (x : ι → ZMod 2) {i : ι} (hi : i ∉ S)
    (hf : Integrable (fun z => (C.queries x z i : ℝ)) X.μ) :
    let q := X.μ.real (X.G x (m-1))
    perMissing δ ≤ q / Real.log 7 * Real.log (q/δ) ∧
      q / Real.log 7 * Real.log (q/δ) ≤ C.meanQueries x i := by
  have hq := X.success_mass hr x (m-1) le_rfl
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h := log_count_lower (C.measurable_count x i) _ hf.integrableOn (by linarith) hd
    (C.ratio_bound hS hr x hi)
  have he : (∫ z in X.G x (m-1), (C.queries x z i : ℝ) ∂X.μ) ≤ C.meanQueries x i :=
    setIntegral_le_integral hf (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  refine ⟨missing_lower hd hd' hq,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ h7,mul_comm (C.meanQueries x i)]
  exact h.trans (mul_le_mul_of_nonneg_left he h7.le)

theorem missing_extended (hS : ReadsOnly X.M S) (hd : 0 < δ) (hd' : δ < 1/2)
    (hr : X.Reliable δ) (x : ι → ZMod 2) {i : ι} (hi : i ∉ S) :
    ENNReal.ofReal (perMissing δ) ≤ ∫⁻ z, (C.queries x z i : ℝ≥0∞) ∂X.μ := by
  have hm : Measurable (fun z => (C.queries x z i : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (C.measurable_count x i)
  have hn : 0 ≤ᵐ[X.μ] fun z => (C.queries x z i : ℝ) :=
    Eventually.of_forall fun _ => Nat.cast_nonneg _
  simp only [← ENNReal.ofReal_natCast]
  by_cases h : (∫⁻ z, ENNReal.ofReal (C.queries x z i : ℝ) ∂X.μ) = ∞
  · exact h.symm ▸ le_top
  have hf := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp h
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
  obtain ⟨h1,h2⟩ := C.appendix_I3 hS hd hd' hr x hi hf
  exact ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- I.1 includes infinite expected cost and needs no assumption on prices. -/
theorem appendix_I1 (hS : ReadsOnly X.M S) (hd : 0 < δ) (hd' : δ < 1/2)
    (hr : X.Reliable δ) (x : ι → ZMod 2) :
    ENNReal.ofReal (((Fintype.card ι - S.card : ℕ) : ℝ) * (1-δ) / Real.log 7 *
      Real.log ((1-δ)/δ)) ≤ ∫⁻ z, ∑ i ∈ Sᶜ, (C.queries x z i : ℝ≥0∞) ∂X.μ := by
  rw [lintegral_finsetSum Sᶜ (f := fun i z => (C.queries x z i : ℝ≥0∞)) (fun i _ =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (C.measurable_count x i))]
  have h := Finset.sum_le_sum (s := Sᶜ) fun i hi =>
    C.missing_extended hS hd hd' hr x (Finset.mem_compl.mp hi)
  rw [Finset.sum_const,Finset.card_compl,nsmul_eq_mul] at h
  rw [show ((Fintype.card ι - S.card : ℕ) : ℝ) * (1-δ) / Real.log 7 *
      Real.log ((1-δ)/δ) = ((Fintype.card ι - S.card : ℕ) : ℝ) * perMissing δ by
        unfold perMissing; ring,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact h

end Ledger
end Experiment
end
end PaperMath.Observation
