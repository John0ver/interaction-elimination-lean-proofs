module

public import PaperMath.Common.BCHSpace
public import PaperMath.Common.LowRadius

/-! J.26 with the two integer characterizations of the radius.
The confidence comparison is not used to prove the range of t. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open Correction BCH
variable {R q : ℕ} {L : ℝ}

def radius (R q : ℕ) := max ⌈(R:ℝ)/(q*ell R)⌉₊ (checks R)

theorem large_ell (hr : 16 ≤ R) : 5 ≤ ell R ∧ (ell R:ℝ) ≤ 4*Real.log R := by
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have hp : (0:ℝ) < R := by linarith
  have hh : 4 < ell R := by
    by_contra! he
    have h : R+1 ≤ 2^ell R := Nat.le_pow_clog (by decide) _
    have h' := h.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) he)
    norm_num at h'
    omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<R+1)
    (by linarith : (R:ℝ)+1 ≤ 2 * R)
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  have hm := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 ((R:ℝ)+1) from
    zero_le_one.trans (one_le_logb_two_succ (by omega)))
  refine ⟨hh,?_⟩
  rw [ell_eq]
  apply hm.le.trans
  rw [Real.logb,← le_sub_iff_add_le,div_le_iff₀ h2]
  nlinarith [two_thirds_lt_log_two,(Acquisition.logs hr).1,Real.log_two_lt_d9]

theorem radius_iff (hr : 16 ≤ R) (hq : 3 ≤ q) (d : ℕ) :
    radius R q ≤ d ↔ R ≤ d*q*ell R ∧ R ≤ d^2 * ell R := by
  have hq0 : (0:ℝ)<q := Nat.cast_pos.mpr (by omega)
  have hel := ell_pos (show 1 ≤ R by omega)
  rw [radius,max_le_iff,checks_minimal (by omega),Nat.ceil_le,
    div_le_iff₀ (by positivity),← mul_assoc]
  norm_cast

theorem appendix_J26 (hr : 16 ≤ R) (hq : 3 ≤ q) :
    1 ≤ radius R q ∧ 2 * radius R q ≤ R := by
  have hr0 : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have he : (5:ℝ) ≤ ell R := by exact_mod_cast (large_ell hr).1
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have hqe : (15:ℝ) ≤ q*ell R := by nlinarith
  have hc := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ R/(q*ell R:ℝ))
  have h1 : (R:ℝ)/(q*ell R) ≤ (R:ℝ)/15 :=
    div_le_div_of_nonneg_left hr0.le (by norm_num) hqe
  have h2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((R:ℝ)/ell R))
  have hs : Real.sqrt ((R:ℝ) / ell R) ≤ (R:ℝ)/2 - 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,(div_le_self hr0.le (by linarith)).trans (by nlinarith)⟩
  refine ⟨le_trans (checks_pos (by omega)) (le_max_right _ _),?_⟩
  have ha : (2:ℝ)*(radius R q:ℝ) ≤ R := by
    rw [radius,Nat.cast_max,checks]
    rcases le_total (⌈(R:ℝ)/(q*ell R)⌉₊:ℝ) (⌈Real.sqrt ((R:ℝ)/ell R)⌉₊:ℝ) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  exact_mod_cast ha

end
end PaperMath.Complete
