module

public import PaperMath.Common.BCHRank

/-! The explicit powers and logarithmic constants in F.48 and F.52. -/
@[expose] public section
namespace PaperMath.Cubic
noncomputable section
open scoped Classical
variable {a : ℕ}

def n (a : ℕ) := 2^a
def R (a : ℕ) := n a ^ 3
def s (a : ℕ) := n a ^ 2
def h (a : ℕ) := R a - s a
def b (a : ℕ) := 32 * n a * (a+1)
def δ (a : ℕ) : ℝ := 1 / 2 ^ b a
def w (a : ℕ) : ℝ := 1 / b a
def L (a : ℕ) : ℝ := Real.log (1/δ a)

theorem inputs (a : ℕ) : δ a = ((1 / 2 ^ b a : ℚ) : ℝ) ∧
    w a = ((1 / b a : ℚ) : ℝ) := by simp [δ,w]

theorem n_pos (a : ℕ) : 0 < n a := by unfold n; positivity
theorem R_pos (a : ℕ) : 0 < R a := pow_pos (n_pos _) _
theorem s_pos (a : ℕ) : 0 < s a := pow_pos (n_pos _) _
theorem b_pos (a : ℕ) : 0 < b a := by have := n_pos a; unfold b; positivity
theorem risk_pos (a : ℕ) : 0 < δ a := by unfold δ; positivity
theorem w_pos (a : ℕ) : 0 < w a := div_pos zero_lt_one (Nat.cast_pos.mpr (b_pos _))

theorem R_eq (a : ℕ) : R a = n a * s a := by unfold R s; ring

theorem missing (a : ℕ) : R a - h a = s a := by
  have hs : s a ≤ R a := by
    rw [R_eq]
    exact Nat.le_mul_of_pos_left _ (n_pos _)
  unfold h
  omega

theorem sixteen_linear (ha : 10 ≤ a) : 16 * (3*a+1) ≤ n a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num [n]
  | succ a ha ih =>
    rw [show n (a+1) = n a * 2 by simp [n,pow_succ]]
    omega

theorem large (ha : 10 ≤ a) : 16 ≤ R a := by
  have hl := sixteen_linear ha
  rw [R_eq]
  exact (show 16 ≤ n a by omega).trans (Nat.le_mul_of_pos_right _ (s_pos _))

theorem log_R (a : ℕ) : Real.log (R a : ℝ) = 3 * a * Real.log 2 := by
  simp only [R,n,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  ring

theorem log_succ (ha : 10 ≤ a) :
    Real.log ((R a:ℝ)+1) < (3 * (a:ℝ) + 1) * Real.log 2 := by
  have hl : (16:ℝ) ≤ R a := by exact_mod_cast large ha
  have hr : 0 < (R a:ℝ) := by linarith
  have hu := Real.log_lt_log (by positivity : 0 < (R a:ℝ)+1)
    (by linarith : (R a:ℝ)+1 < (R a:ℝ)*2)
  rw [Real.log_mul hr.ne' (by norm_num),log_R] at hu
  linarith

theorem L_eq (a : ℕ) :
    L a = 32 * (n a:ℝ) * ((a:ℝ)+1) * Real.log 2 := by
  rw [L,δ,one_div_one_div,Real.log_pow]
  simp [b]

theorem price_eq (a : ℕ) : w a * L a = Real.log 2 := by
  have := b_pos a
  rw [w,L,δ,one_div_one_div,Real.log_pow]
  field_simp

theorem L_pos (a : ℕ) : 0 < L a := by
  have := n_pos a
  rw [L_eq]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

theorem log_bound (ha : 10 ≤ a) : Real.log ((R a:ℝ)+1) ≤ L a := by
  have hn : (1:ℝ) ≤ n a := by exact_mod_cast (show 1 ≤ n a from n_pos _)
  apply (log_succ ha).le.trans
  rw [L_eq]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

theorem check_bound (k : ℕ) :
    geometricG (⊤ : Submodule (ZMod 2) (Fin k → ZMod 2)) ≤ 4 * residualScale k := by
  obtain ⟨V,hv⟩ := BCH.check_space k
  exact (geometricG_le (show V ≤ ⊤ from le_top)).trans
    ((add_le_add le_rfl (tau_le_certificate hv.2.2)).trans hv.cost)

theorem scale_le (ha : 10 ≤ a) : 4 * residualScale (R a) ≤ (s a:ℝ) := by
  have ht : 16 * (3 * (a:ℝ)+1) ≤ n a := by exact_mod_cast sixteen_linear ha
  have hl : Real.logb 2 ((R a:ℝ)+1) ≤ 3 * (a:ℝ)+1 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (log_succ ha).le
  have hu := mul_le_mul_of_nonneg_left (show 16 * Real.logb 2 ((R a:ℝ)+1) ≤ n a by
    linarith only [ht,hl]) (Nat.cast_nonneg (α := ℝ) (R a))
  have hR : (R a:ℝ) * n a = (s a:ℝ)^2 := by simp only [R,s,Nat.cast_pow]; ring
  unfold residualScale
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<4),Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith only [hu,hR]⟩

theorem appendix_F52 (ha : 10 ≤ a) :
    let V := (⊤ : Submodule (ZMod 2) (Fin (h a) → ZMod 2))
    geometricF V ≤ geometricG V ∧ geometricG V ≤ 4 * residualScale (h a) ∧
      4 * residualScale (h a) ≤ (s a:ℝ) :=
  ⟨geometricF_le_geometricG _,check_bound _,
    (mul_le_mul_of_nonneg_left (BCH.scale_mono (show h a ≤ R a from Nat.sub_le _ _))
      (by norm_num : (0:ℝ) ≤ 4)).trans (scale_le ha)⟩

theorem appendix_F53 (ha : 10 ≤ a) {φ : ℝ} (hφ : (s a:ℝ) ≤ φ) :
    (R a:ℝ) * Real.log ((R a:ℝ)+1) < (R a:ℝ)*(3*a+1)*Real.log 2 ∧
    (R a:ℝ)*(3*a+1)*Real.log 2 ≤ 512*(R a:ℝ)*(a+1)*Real.log 2 ∧
    512*(R a:ℝ)*(a+1)*Real.log 2 ≤ 16 * L a * φ := by
  have hp : 0 < (R a:ℝ) := Nat.cast_pos.mpr (R_pos _)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by linarith only [mul_lt_mul_of_pos_left (log_succ ha) hp],?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ h2.le
    nlinarith only [hp,mul_nonneg hp.le (Nat.cast_nonneg a)]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hφ
      (mul_nonneg (by norm_num) (L_pos _).le))
    rw [L_eq,R_eq,Nat.cast_mul]
    exact le_of_eq (by ring)

end
end PaperMath.Cubic
