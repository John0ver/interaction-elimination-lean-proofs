module

public import PaperMath.Common.InteractiveParameters

/-! B.25–B.26. Monotonicity in each positive argument, with the exact intermediate constants used in the appendix. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open SignatureCounting Interactive


namespace ShortBound

def size (u v : ℝ) := u * (1 + Real.log (1 + v/u))

theorem left {u U v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u < U) :
    size u v < size U v := by
  have hU := hu.trans h
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+v/u)/(1+v/U))
  rw [Real.log_div (by positivity) (by positivity)] at h₁
  have h₂ : (1+v/u)/(1+v/U) ≤ U/u := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h₃ : u * (1 + Real.log (1+v/u)) ≤ U + u * Real.log (1+v/U) := by
    have h₄ : 1 + Real.log (1+v/u) ≤ U/u + Real.log (1+v/U) := by linarith
    apply (mul_le_mul_of_nonneg_left h₄ hu.le).trans
    rw [mul_add,mul_div_cancel₀ _ hu.ne']
  have hp := Real.log_pos (by linarith [div_pos hv hU] : 1 < 1 + v/U)
  unfold size
  linarith only [h₃,mul_lt_mul_of_pos_right h hp]

theorem right {u v V : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (h : v < V) :
    size u v < size u V := by
  apply mul_lt_mul_of_pos_left _ hu
  apply add_lt_add_right
  exact Real.log_lt_log (by positivity) (by gcongr)

theorem appendix_B25 {k Φ : ℝ} (hk : 1/16 < k) (hlo : k < Φ/16384) :
    (cutoff k : ℝ) ≤ Φ/1024 + 1 ∧ Φ/1024 + 1 < Φ/512 := by
  obtain ⟨hΦ,_⟩ := Interactive.appendix_B25 hk hlo
  have ht := (cutoff_bounds hk).2.2
  constructor <;> linarith

theorem appendix_B26 {ℓ m : ℕ} {Φ : ℝ} (hℓ : 0 < ℓ) (he : (ℓ:ℝ) < Φ/512)
    (hm : (m:ℝ) ≤ Φ) (hΦ : 1024 < Φ) :
    Real.log (countBound ℓ m) ≤ (Φ/512+1) * Real.log 2 + Φ/512 * (1 + Real.log 513) ∧
    (Φ/512+1) * Real.log 2 + Φ/512 * (1 + Real.log 513) < 181/10240 * Φ ∧
    (181:ℝ)/10240 < 1/50 := by
  have hℓp : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  have hp : 0 < Φ := by linarith
  have h₁ : size ℓ m ≤ size ℓ Φ := by
    rcases hm.eq_or_lt with h | h
    · rw [h]
    · exact (right hℓp (Nat.cast_nonneg _) h).le
  have h₂ := left hℓp hp he
  have h₃ : size (Φ/512) Φ = Φ/512 * (1 + Real.log 513) := by
    rw [size,show 1 + Φ/(Φ/512) = 513 by field_simp; ring]
  rw [h₃] at h₂
  refine ⟨(log_countBound m hℓ).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le)
    (h₁.trans h₂.le)),?_,by norm_num⟩
  have h7 : Real.log 2 < 7/10 := by linarith [Real.log_two_lt_d9]
  linarith only [hΦ,mul_lt_mul_of_pos_left h7 (by positivity : 0 < Φ/512+1),
    mul_lt_mul_of_pos_left log_513_lt (by positivity : 0 < Φ/512)]

end ShortBound

end
end PaperMath.Bridge
