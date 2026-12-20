module

public import PaperMath.Appendix.B6Lower

/-! B.48–B.51, testing before the first current paid bit. The agent
and expert may have different private states in the comparison world.
The transfer uses the common public prefix and the same agent state. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}

namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ) (H : Public ι) (o : List (ι × Bool))

def beforePayment (x : ι → ZMod 2) : ℝ :=
  (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p (observedBits x)
    (Transcript.Protocol.retained (X.blockMask j) (fun K => K = H) (X.answer x j.val))

theorem two_root_transfer (x y : ι → ZMod 2) (hH : completed H = j.val)
    (he : X.earlier j x = X.earlier j y) (hne : X.answer x j.val ≠ X.answer y j.val) :
    X.beforePayment a e j k H o x ≤ X.prefixError a e j k H o y := by
  have hm : X.P.Matches (X.M.mulVec x) (X.M.mulVec y) e e (fun K => K = H) H := by
    intro tail _ ht
    have hnil : tail = [] := by
      have hlen := congrArg List.length ht
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hnil]
    trivial
  have h := X.P.same_prefix_transfer a (X.M.mulVec x) (X.M.mulVec y) e e
    (X.answer x) (X.answer y) j.val k H o (observedBits x) (observedBits y)
    (X.blockMask j) (fun K => K = H) (earlier_answers X.stage X.u x y _ (X.earlier_eq j x y he))
    hne (X.blockMask_covers j x y he) hH.le hm X.low X.high
  exact h.trans (mul_le_of_le_one_left (X.error_nonneg a e j k H o y)
    (pow_le_one₀ (by norm_num) (by norm_num)))

/-- Arbitrary conditional laws of the complete hidden worlds given roots
a and b. Independent averaging does not identify the future coordinates. -/
theorem appendix_B49 (hH : completed H = j.val)
    (p q : (ι → ZMod 2) → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hs : ∑ x, p x = 1) (ht : ∑ y, q y = 1)
    (hpair : ∀ x y, 0 < p x → 0 < q y → X.earlier j x = X.earlier j y ∧
      X.answer x j.val ≠ X.answer y j.val) :
    (∑ x, p x * X.beforePayment a e j k H o x) ≤
      ∑ y, q y * X.prefixError a e j k H o y := by
  have h (x y) : p x * q y * X.beforePayment a e j k H o x ≤
      p x * q y * X.prefixError a e j k H o y := by
    rcases (hp x).eq_or_lt with he|he
    · simp [← he]
    rcases (hq y).eq_or_lt with hf|hf
    · simp [← hf]
    obtain ⟨hl,hn⟩ := hpair x y he hf
    exact mul_le_mul_of_nonneg_left
      (X.two_root_transfer a e j k H o x y hH hl hn) (mul_nonneg (hp x) (hq y))
  have hu := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => h x y
  simp only [← Finset.sum_mul,← Finset.mul_sum,ht,mul_one] at hu
  simpa only [mul_assoc,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul] using hu

end Experiment

namespace View
variable {pa pb q a e eb n : ℝ}

theorem appendix_B48 (hpa : 1/16 ≤ pa) (hsmall : a + e ≤ (1/1024)/2)
    (hrest : pa * (1 - q) ≤ a + e) :
    1/32 ≤ pa * q ∧ 1/2 ≤ q := by
  refine ⟨by linarith,?_⟩
  by_contra! h
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem appendix_B50 {N : Ω → ℕ} (hm : Measurable N) (S : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) S μ) (hq : 0 < μ.real S)
    (h : (∫ z in S, (1/7 : ℝ) ^ N z ∂μ) ≤ eb) :
    0 < eb ∧ μ.real S * Real.exp (-(Real.log 7) * ((∫ z in S, (N z:ℝ) ∂μ) / μ.real S)) ≤ eb := by
  have hu := (conditional_jensen hm S hi hq).trans h
  exact ⟨lt_of_lt_of_le (by positivity) hu,hu⟩

theorem appendix_B51 {N : Ω → ℕ} (hm : Measurable N) (S : Set Ω)
    (hi : IntegrableOn (fun z => (N z : ℝ)) S μ)
    (ha : 1/16 ≤ pa) (hb : 1/1024 ≤ pb) (hsmall : a + e ≤ (1/1024)/2) (ha0 : 0 ≤ a)
    (hrest : pa * (1 - μ.real S) ≤ a + e)
    (ht : (∫ z in S, (1/7 : ℝ) ^ N z ∂μ) ≤ eb)
    (he : pb * eb ≤ e) (hn : pa * (∫ z in S, (N z:ℝ) ∂μ) ≤ n) :
    0 < e ∧ Real.log ((1/1024) / (2 * e)) / (32 * Real.log 7) ≤ n := by
  obtain ⟨hpq,hq⟩ := appendix_B48 ha hsmall hrest
  have hq0 : 0 < μ.real S := by linarith
  have heb := (appendix_B50 hm S hi hq0 ht).1
  have hbe : 1/1024 * eb ≤ e := (mul_le_mul_of_nonneg_right hb heb.le).trans he
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) hbe
  have hlo : 0 ≤ Real.log ((1/1024) / (2 * e)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hh := Real.log_le_log (by positivity : (0:ℝ) < (1/1024) / (2 * e))
    (show (1/1024) / (2 * e) ≤ μ.real S / eb by
      rw [div_le_div_iff₀ (by positivity) heb]
      linarith only [hbe,mul_le_mul_of_nonneg_right hq he0.le])
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  refine ⟨he0,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hpa : 0 < pa := by linarith
  have hu := log_count_lower hm S hi hq0 heb ht
  linarith only [mul_le_mul_of_nonneg_left hu hpa.le,mul_le_mul_of_nonneg_left hn h7.le,
    mul_le_mul_of_nonneg_right hpq hlo,mul_le_mul_of_nonneg_left hh (mul_nonneg hpa.le hq0.le)]

end View
end
end PaperMath.Observation
