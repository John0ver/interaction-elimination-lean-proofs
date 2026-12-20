module

public import PaperMath.Appendix.L2

/-! L.11–L.12 and L.25. Integer powers account for both the ceiling and the strict girth inequality. The estimates hold independently of the confidence and prices. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g : ℕ}

theorem HighGirth.width (h : HighGirth D g) : n ≤ r := by
  have hd := h.2.1.2.2.2.1
  unfold dense at hd
  omega

theorem HighGirth.wide (h : HighGirth D g) : 2^32 ≤ r :=
  (le_trans (by decide : 2^32 ≤ 14^16) h.1).trans h.width

theorem HighGirth.pos (h : HighGirth D g) : 1 ≤ r := h.1.pos.trans_le h.width
theorem HighGirth.gpos (h : HighGirth D g) : 1 ≤ g := h.2.1.2.2.2.2.pos

theorem HighGirth.edges (h : HighGirth D g) : r ≤ 4*n :=
  h.2.1.2.1.edges h.2.1.1.1

theorem HighGirth.girth_lower (h : HighGirth D g) : BCH.ell r ≤ 32*g := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
  have hl : Real.logb 14 n < ((4*g:ℕ):ℝ) := by
    push_cast
    linarith [h.2.2]
  have hpow := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 14) hn).mp hl
  rw [Real.rpow_natCast] at hpow
  have hp : n < 14^(4*g) := by exact_mod_cast hpow
  have hn2 : n < 2^(16*g) := by
    apply hp.trans_le
    calc
      _ ≤ (2^4)^(4*g) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul,show 4*(4*g) = 16*g by omega]
  have he : r+1 ≤ 2^(16*g+2) := by
    rw [pow_add]
    have := h.edges
    omega
  have hg := h.gpos
  exact le_trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr he) (by omega)

theorem HighGirth.d_le (h : HighGirth D g) : d₀ n ≤ 4 * BCH.ell r := by
  have ha := BCH.ell_pos h.pos
  have hm : Nat.clog 2 n ≤ BCH.ell r := Nat.clog_mono_right 2 (h.width.trans (Nat.le_succ r))
  unfold d₀
  omega

theorem HighGirth.girth_upper (h : HighGirth D g) : g ≤ 4*BCH.ell r :=
  (Graph.girth_upper h.2.1.1.1 h.2.1.2.2.2.2 h.2.1.2.2.2.1).trans h.d_le

theorem HighGirth.size (h : HighGirth D g) (P : Boundary D g) : P.bits ≤ 4*BCH.ell r^2 := by
  have ha : BCH.ell n ≤ BCH.ell r := Nat.clog_mono_right _ (Nat.succ_le_succ h.width)
  apply P.size.trans
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul ((Nat.sub_le _ _).trans h.girth_upper) ha

theorem cube_dyadic (q : ℕ) (hq : 32 ≤ q) : 3600*(q+1)^3 ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have hl : (q+1+1)^3 ≤ (q+1)^3*2 := by
      nlinarith [Nat.mul_le_mul_left q hq,Nat.mul_le_mul_left (q^2) hq]
    rw [pow_succ]
    exact le_trans (Nat.mul_le_mul_left _ hl) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

theorem cube_large (hr : 2^32 ≤ r) : 3600*BCH.ell r^3 ≤ r := by
  have hp : r ≠ 0 := by omega
  have hq := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp).mpr hr
  have he : BCH.ell r ≤ Nat.log 2 r + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_succ_log_self (by decide) r)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 3)).trans
    ((cube_dyadic _ hq).trans (Nat.pow_log_le_self _ hp))

theorem HighGirth.cube (h : HighGirth D g) : 3600*BCH.ell r^3 ≤ r := cube_large h.wide

theorem HighGirth.mass_lower (h : HighGirth D g) : (r:ℝ)/(20*BCH.ell r) ≤ mass D := by
  have hd : 0 < d₀ n := by unfold d₀; omega
  apply le_trans _ (Graph.mass_lower h.2.1.1.1 h.2.1.2.2.2.1)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact_mod_cast (by have := h.d_le; omega : 5*d₀ n ≤ 20*BCH.ell r)

theorem HighGirth.ratio (h : HighGirth D g) : (r:ℝ)/g ≤ 32*r / (BCH.ell r:ℝ) := by
  have hg := h.gpos
  have ha := BCH.ell_pos h.pos
  have hl : (BCH.ell r:ℝ) ≤ 32*g := by exact_mod_cast h.girth_lower
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r)]

theorem HighGirth.mass_upper (h : HighGirth D g) : mass D ≤ 32*r / (BCH.ell r:ℝ) :=
  (h.2.1.2.2.2.2.distance.upper h.gpos).trans h.ratio

end
end PaperMath.Graph
