module

public import PaperMath.Common.CorrectionCost

/-! J.9–J.11. The low-confidence branch uses the exact two ceilings
and the floor specified by the paper. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
variable {R q v : ℕ} {δ L : ℝ}

def precision (δ : ℝ) := ⌈Real.logb 2 (1/δ)⌉₊
def width (q : ℕ) := ⌈Real.logb 2 ((q:ℝ)+1)⌉₊
def lowRadius (R q v : ℕ) := ⌊(R:ℝ) / (16*q*v)⌋₊

theorem log_succ_one (hL : 2 ≤ L) : 1 < Real.log (L+1) := by
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

theorem precision_spec (hd : 0 < δ) (he : δ ≤ 1/8) :
    3 ≤ precision δ ∧ Real.log (1/δ) < precision δ ∧
    (precision δ:ℝ) ≤ 2 * Real.log (1/δ) := by
  let L := Real.log (1/δ)
  have hL : 2 ≤ L := Acquisition.log_eight hd he
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : L < Real.logb 2 (1/δ) := by
    rw [Real.logb,lt_div_iff₀ h2]
    change L * Real.log 2 < L
    nlinarith [Real.log_two_lt_d9]
  have hl : L < (precision δ:ℝ) := hlt.trans_le (Nat.le_ceil _)
  have ha : (2:ℝ) < precision δ := hL.trans_lt hl
  have hh := Nat.ceil_lt_add_one (le_trans (by linarith : 0 ≤ L) hlt.le)
  refine ⟨by exact_mod_cast ha,hl,hh.le.trans ?_⟩
  rw [Real.logb,← le_sub_iff_add_le,div_le_iff₀ h2]
  change L ≤ (2*L-1)*Real.log 2
  nlinarith [two_thirds_lt_log_two]

theorem appendix_J9 (hd : 0 < δ) (he : δ ≤ 1/8) :
    Real.log (1/δ) < precision δ ∧ (precision δ:ℝ) ≤ 2*Real.log (1/δ) ∧
    (width (precision δ):ℝ) ≤ 4 * Real.log (Real.log (1/δ)+1) := by
  obtain ⟨_,h,hq⟩ := precision_spec hd he
  refine ⟨h,hq,?_⟩
  let L := Real.log (1/δ)
  have hL : 2 ≤ L := Acquisition.log_eight hd he
  have hs : (precision δ:ℝ)+1 ≤ (L+1)^2 := by
    change (precision δ:ℝ) ≤ 2*L at hq
    nlinarith
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  apply (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show 1 ≤ (precision δ:ℝ)+1 by simp))).le.trans
  rw [Real.logb,← le_sub_iff_add_le,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  change _ ≤ (4*Real.log (L+1)-1)*Real.log 2
  nlinarith [two_thirds_lt_log_two,log_succ_one hL]

theorem width_spec (q : ℕ) : q + 1 ≤ 2^width q ∧
    ∀ i, i < width q → 2^i ≤ q := by
  have h (i : ℕ) : width q ≤ i ↔ q+1 ≤ 2^i := by
    rw [width,Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    norm_cast
  refine ⟨(h _).mp le_rfl,?_⟩
  intro i hi
  exact Nat.le_of_lt_succ (lt_of_not_ge (fun a => (not_le.mpr hi) ((h i).mpr a)))

theorem wide (hq : 1024 ≤ q) : 11 ≤ width q ∧ 64*width q ≤ q := by
  have hv : 10 < width q := by
    by_contra! h
    have := (width_spec q).1.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) h)
    norm_num at this
    omega
  have h (n : ℕ) (hn : 10 ≤ n) : 64*(n+1) ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hh := (h (width q - 1) (by omega)).trans ((width_spec q).2 _ (by omega))
  exact ⟨hv,by omega⟩

theorem appendix_J11 (hq : 1024 ≤ q) (hv : 11 ≤ v) (hvq : 64*v ≤ q)
    (hr : q^2 ≤ 4*R) :
    1 ≤ lowRadius R q v ∧ (R:ℝ)/(32*q*v) ≤ (lowRadius R q v : ℝ) ∧
    (lowRadius R q v : ℝ) ≤ (R:ℝ)/(16*q*v) ∧ 2 * lowRadius R q v < R := by
  have hq' : (1024:ℝ) ≤ q := by exact_mod_cast hq
  have hv' : (11:ℝ) ≤ v := by exact_mod_cast hv
  have hvq' : (64:ℝ)*v ≤ q := by exact_mod_cast hvq
  have hr' : (q:ℝ)^2 ≤ 4*R := by exact_mod_cast hr
  have hq0 : (0:ℝ)<q := by linarith
  have hv0 : (0:ℝ)<v := by linarith
  let x := (R:ℝ)/(16*q*v)
  have hx : 1 ≤ x := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have ht : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have ht' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast ht
  have hu := Nat.floor_le (zero_le_one.trans hx)
  refine ⟨ht,?_,hu,?_⟩
  · rw [show (R:ℝ)/(32*q*v) = x/2 by unfold x; ring]
    change x/2 ≤ (⌊x⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one x]
  · have h2 : (2:ℝ) < 16*q*v := by nlinarith
    have h3 : (⌊x⌋₊:ℝ) * (16*q*v) ≤ R := (le_div_iff₀ (by positivity)).mp hu
    have h4 : (2:ℝ) * ⌊x⌋₊ < R := by nlinarith
    exact_mod_cast h4

end
end PaperMath.Correction
