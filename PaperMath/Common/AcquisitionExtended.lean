module

public import PaperMath.Common.AcquisitionAverage

/-! Extended-real version of H.1. An infinite expectation at any one
world already makes both lower bounds immediate. No integrability
hypothesis is needed in this statement. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open MeasureTheory Filter Transcript.Protocol
open scoped Classical ENNReal
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} (C : X.Ledger) {δ w γ : ℝ}

def expected (x : ι → ZMod 2) := ∫⁻ z, ENNReal.ofReal (C.count x z) ∂X.μ

theorem measurable_count_total (x : ι → ZMod 2) : Measurable (C.count x) :=
  ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (C.measurable_paid x)).add
    (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (C.measurable_count x i))

theorem count_nn (x : ι → ZMod 2) : 0 ≤ᵐ[X.μ] C.count x :=
  Eventually.of_forall fun z => by change 0 ≤ C.count x z; rw [count_eq]; positivity

theorem extended (hR : 16 ≤ Fintype.card ι) (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    ENNReal.ofReal ((Fintype.card ι:ℝ)/4) ≤
        (∑ x, C.expected x) / Fintype.card (ι → ZMod 2) ∧
    ∃ x, ENNReal.ofReal ((Fintype.card ι:ℝ)/4) ≤ C.expected x := by
  have hn : 0 < (Fintype.card (ι → ZMod 2):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h : ∀ x, C.expected x ≠ ⊤
  · have hi (x) := (lintegral_ofReal_ne_top_iff_integrable
        (C.measurable_count_total x).aestronglyMeasurable (C.count_nn x)).mp (h x)
    have hi' (x) : ENNReal.ofReal (∫ z, C.count x z ∂X.μ) = C.expected x :=
      ofReal_integral_eq_lintegral_ofReal (hi x) (C.count_nn x)
    have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast hR
    have hl : (Fintype.card ι:ℝ)/4 * Fintype.card (ι → ZMod 2) ≤
        ∑ x, ∫ z, C.count x z ∂X.μ := by
      have ha : 2*((Fintype.card ι:ℝ)/4) + 2 ≤ ((Fintype.card ι:ℝ)+1)*(1-δ) := by
        linarith only [hr,mul_le_mul_of_nonneg_left he
          (show 0 ≤ (Fintype.card ι:ℝ)+1 by positivity)]
      linarith only [C.integrated_count hi hrisk,mul_le_mul_of_nonneg_right ha hn.le]
    constructor
    · have hf := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hn).mpr hl)
      rw [ENNReal.ofReal_div_of_pos hn,ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun x _ => integral_nonneg_of_ae (C.count_nn x))] at hf
      simp_rw [hi'] at hf
      exact hf
    · obtain ⟨x,_,hx⟩ := Finset.exists_le_of_sum_le
        (f := fun _ : ι → ZMod 2 => (Fintype.card ι:ℝ)/4)
        (g := fun x => ∫ z, C.count x z ∂X.μ) Finset.univ_nonempty
        (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]; exact hl)
      exact ⟨x,(ENNReal.ofReal_le_ofReal hx).trans_eq (hi' x)⟩
  · push Not at h
    obtain ⟨x,hx⟩ := h
    have hh : (∑ y, C.expected y) = ⊤ := top_unique
      (hx.ge.trans (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ x)))
    rw [hh,ENNReal.top_div_of_ne_top (by finiteness)]
    exact ⟨le_top, x,le_top.trans hx.ge⟩

theorem extended_fee (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    ∃ x, ENNReal.ofReal ((Fintype.card ι:ℝ)/4 * min γ w) ≤
      ∫⁻ z, ENNReal.ofReal (C.fee w γ x z) ∂X.μ := by
  obtain ⟨x,hx⟩ := (C.extended hR he hrisk).2
  have hn := le_min hg.le hw.le
  refine ⟨x,?_⟩
  rw [mul_comm,ENNReal.ofReal_mul hn]
  apply le_trans (mul_le_mul_of_nonneg_left hx bot_le)
  rw [expected,← lintegral_const_mul _ (C.measurable_count_total x).ennreal_ofReal]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul hn]
  apply ENNReal.ofReal_le_ofReal
  rw [count,fee,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))

end
end PaperMath.Observation.Experiment.Ledger
