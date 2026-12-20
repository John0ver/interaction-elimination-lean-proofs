module

public import PaperMath.Common.CubicScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! F.49. Exact exponents and limits along the specified integer family. -/
@[expose] public section
namespace PaperMath.Cubic
noncomputable section
open Filter Topology
variable {a : ℕ}

theorem powers (a : ℕ) :
    (R a:ℝ) ^ ((1:ℝ)/3) = n a ∧ (R a:ℝ)^((2:ℝ)/3) = s a := by
  have hh (t : ℕ) : (R a:ℝ) ^ ((t:ℝ)/3) = (n a:ℝ)^t := by
    rw [R,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      show ((3:ℕ):ℝ) * ((t:ℝ)/3) = t by push_cast; ring,Real.rpow_natCast]
  exact ⟨by simpa using hh 1,by simpa [s] using hh 2⟩

theorem theta_L (ha : 10 ≤ a) :
    10 * ((R a:ℝ)^((1:ℝ)/3) * Real.log (R a)) ≤ L a ∧
    L a ≤ 12 * ((R a:ℝ)^((1:ℝ)/3) * Real.log (R a)) := by
  rw [(powers a).1,log_R,L_eq]
  have hh : (10:ℝ) ≤ a := by exact_mod_cast ha
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n a))
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  constructor <;> linarith only [hn,mul_le_mul_of_nonneg_right hh hn]

theorem square_le (ha : 10 ≤ a) : a^2 ≤ n a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num [n]
  | succ a ha ih =>
    rw [show n (a+1) = n a * 2 by simp [n,pow_succ]]
    nlinarith

theorem confidence_ratio (ha : 10 ≤ a) {φ : ℝ} (hs : (s a:ℝ) ≤ φ) :
    L a / φ ≤ 32 * ((a:ℝ)+1) * Real.log 2 / n a ∧
    32 * ((a:ℝ)+1) * Real.log 2 / n a ≤ 64 * Real.log 2 / a := by
  have hn : 0 < (n a:ℝ) := Nat.cast_pos.mpr (n_pos _)
  have hh : (10:ℝ) ≤ a := by exact_mod_cast ha
  have hp : 0 < (a:ℝ) := by linarith
  have hs0 : 0 < (s a:ℝ) := Nat.cast_pos.mpr (s_pos _)
  constructor
  · apply (div_le_div_of_nonneg_left (L_pos a).le hs0 hs).trans
    rw [L_eq,s,Nat.cast_pow]
    exact le_of_eq (by field_simp)
  · have ht : (a:ℝ)^2 ≤ n a := by exact_mod_cast square_le ha
    have h : ((a:ℝ)+1)*a ≤ 2 * n a := by nlinarith
    rw [div_le_div_iff₀ hn hp]
    linarith only [mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem confidence_limit (φ : ℕ → ℝ) (hs : ∀ a, 10 ≤ a → (s a:ℝ) ≤ φ a) :
    Tendsto (fun a => L a / φ a) atTop (𝓝 0) := by
  have hu : Tendsto (fun a : ℕ => 64 * Real.log 2 / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop 10] with a ha
    exact div_nonneg (L_pos a).le ((Nat.cast_nonneg _).trans (hs a ha))
  · filter_upwards [eventually_ge_atTop 10] with a ha
    exact (confidence_ratio ha (hs a ha)).1.trans (confidence_ratio ha (hs a ha)).2

theorem outside (φ : ℕ → ℝ) (hs : ∀ a, 10 ≤ a → (s a:ℝ) ≤ φ a) :
    Tendsto R atTop atTop ∧ ∀ᶠ a in atTop, 4 < R a ∧ L a < φ a := by
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun a => (show n a ≤ R a by
      rw [R_eq]; exact Nat.le_mul_of_pos_right _ (s_pos a)))
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  refine ⟨ht,?_⟩
  filter_upwards [eventually_ge_atTop 10,ht.eventually (eventually_gt_atTop 4),
    (confidence_limit φ hs).eventually (gt_mem_nhds zero_lt_one)] with a ha hr hl
  have hp : 0 < φ a := (Nat.cast_pos.mpr (s_pos a)).trans_le (hs a ha)
  exact ⟨hr,by simpa using (div_lt_iff₀ hp).mp hl⟩

end
end PaperMath.Cubic
