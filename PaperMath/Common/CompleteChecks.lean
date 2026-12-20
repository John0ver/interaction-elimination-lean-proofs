module

public import PaperMath.Common.CompleteRadius
public import PaperMath.Common.LowPrice

/-! J.27–J.28, retaining the rounding terms in both the number of
checks and the reciprocal of the chosen correction radius. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open BCH Correction
variable {R q : ℕ} {L : ℝ}

theorem sqrt_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt (x/y) * y = Real.sqrt (x*y) := by
  have h := Real.sq_sqrt (div_nonneg hx hy.le)
  have h1 := Real.sq_sqrt (mul_nonneg hx hy.le)
  have h2 : (Real.sqrt (x/y)*y)^2 = (Real.sqrt (x*y))^2 := by
    rw [mul_pow,h,h1]
    field_simp
  nlinarith [mul_nonneg (Real.sqrt_nonneg (x/y)) hy.le,Real.sqrt_nonneg (x*y)]

theorem appendix_J27 (hr : 16 ≤ R) (hq : 3 ≤ q) :
    (radius R q:ℝ) * ell R ≤ (R:ℝ)/q + Real.sqrt (R*ell R:ℝ) + 2*ell R ∧
    (R:ℝ)/radius R q ≤ Real.sqrt (R*ell R:ℝ) ∧
    (radius R q:ℝ) * ell R ≤ (R:ℝ)/q + 6*residualScale R ∧
    (R:ℝ)/radius R q ≤ 2*residualScale R := by
  have hr1 : 1 ≤ R := by omega
  have he : 0 < (ell R:ℝ) := Nat.cast_pos.mpr (ell_pos hr1)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr hr1
  have ht : 0 < (radius R q:ℝ) := Nat.cast_pos.mpr (appendix_J26 hr hq).1
  have h1 := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ R/(q*ell R:ℝ))
  have h2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((R:ℝ)/ell R))
  have hb : (radius R q:ℝ) * ell R ≤ (R:ℝ)/q + Real.sqrt (R*ell R:ℝ) + 2*ell R := by
    rw [radius,Nat.cast_max,checks,← sqrt_product hr'.le he]
    have hs : (R:ℝ)/(q*ell R) * ell R = (R:ℝ)/q := by field_simp
    rw [← hs]
    have h := max_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) (a := (⌈(R:ℝ)/(q*ell R)⌉₊:ℝ))
      (b := (⌈Real.sqrt ((R:ℝ)/ell R)⌉₊:ℝ))
    apply (mul_le_mul_of_nonneg_right h he.le).trans
    linarith only [mul_le_mul_of_nonneg_right h1.le he.le,mul_le_mul_of_nonneg_right h2.le he.le]
  have hc : (R:ℝ)/radius R q ≤ Real.sqrt (R*ell R:ℝ) := by
    have hj : Real.sqrt ((R:ℝ)/ell R) ≤ radius R q :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [← sqrt_product hr'.le he,div_le_iff₀ ht]
    have hh := mul_le_mul_of_nonneg_left hj (mul_nonneg
      (Real.sqrt_nonneg ((R:ℝ)/ell R)) he.le)
    apply le_trans _ hh
    rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ he.ne']
  have hel : (ell R:ℝ) ≤ R := by exact_mod_cast (ResidualParameters.ell_bounds hr1).2.1
  have hlow : (ell R:ℝ) ≤ Real.sqrt (R*ell R:ℝ) := by
    rw [Real.le_sqrt he.le (by positivity),sq]
    exact mul_le_mul_of_nonneg_right hel he.le
  have ha : Real.sqrt (R*ell R:ℝ) ≤ 2*residualScale R := by
    linarith only [(checks_cost hr1).2,Real.sqrt_nonneg (R*ell R:ℝ)]
  exact ⟨hb,hc,by linarith only [hb,hlow,ha],hc.trans ha⟩

theorem appendix_J28 (hr : 16 ≤ R) (hq : 3 ≤ q)
    (hL : 2 ≤ L) (hl : Real.log R ≤ L) (hu : (q:ℝ) ≤ 2*L) :
    (R:ℝ) / radius R q ≤ q * (ell R:ℝ) ∧ (q:ℝ) * ell R ≤ 8 * L^2 ∧
    Real.log ((R:ℝ) / radius R q) ≤ 4 * Real.log (L+1) := by
  have hr0 : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (radius R q:ℝ) := Nat.cast_pos.mpr (appendix_J26 hr hq).1
  have h1 : (R:ℝ) / radius R q ≤ q * (ell R:ℝ) := by
    rw [div_le_iff₀ ht,mul_comm _ (radius R q:ℝ),← mul_assoc]
    exact_mod_cast ((radius_iff hr hq _).mp le_rfl).1
  have h2 : (q:ℝ)*ell R ≤ 8*L^2 := by
    have hel : (ell R:ℝ) ≤ 4*L := by linarith [(large_ell hr).2]
    linarith only [mul_le_mul hu hel (Nat.cast_nonneg _) (by linarith)]
  refine ⟨h1,h2,(Real.log_le_log (by positivity) (h1.trans h2)).trans ?_⟩
  have hl0 : 0 < L := by linarith
  have h8 : Real.log 8 ≤ 2*Real.log (L+1) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<8)
      (show 8 ≤ (L+1)^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    exact h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
  linarith [Real.log_le_log hl0 (by linarith : L ≤ L+1)]

end
end PaperMath.Complete
