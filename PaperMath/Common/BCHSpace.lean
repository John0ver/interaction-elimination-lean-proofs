module

public import PaperMath.Appendix.K1
public import PaperMath.Appendix.AExplicitConstants
public import PaperMath.Appendix.GPowerConstruction
public import PaperMath.Common.CoordinateLifting

/-! Power checks for F.28 and F.38. Retain the actual parity-check
space, its rank, the kernel distance and the uniform certificate. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open scoped Classical
variable {n : ℕ}

def ell (n : ℕ) := Nat.clog 2 (n + 1)
def checks (n : ℕ) := Nat.ceil (Real.sqrt ((n:ℝ) / ell n))
def distance (n : ℕ) := 2 * checks n + 1

theorem ell_eq (n : ℕ) : ell n = Nat.ceil (Real.logb 2 ((n:ℝ)+1)) := by
  rw [show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by simp,show (2:ℝ) = ((2:ℕ):ℝ) by rfl,
    Real.natCeil_logb_natCast]
  rfl

theorem ell_pos (hn : 1 ≤ n) : 0 < ell n :=
  Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n+1)

theorem checks_minimal (hn : 1 ≤ n) (t : ℕ) :
    checks n ≤ t ↔ n ≤ t^2 * ell n := by
  have hp := ell_pos hn
  rw [checks,Nat.ceil_le,Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
  simp only [Nat.cast_nonneg,true_and]
  norm_cast

theorem checks_pos (hn : 1 ≤ n) : 0 < checks n := by
  have h := (checks_minimal hn (checks n)).mp le_rfl
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at h
  omega

theorem checks_cost (hn : 1 ≤ n) :
    ((checks n * ell n:ℕ):ℝ) + (n:ℝ) / distance n ≤
      (5/2:ℝ) * Real.sqrt ((n:ℝ) * ell n) ∧
    (5/2:ℝ) * Real.sqrt ((n:ℝ) * ell n) < 4 * residualScale n := by
  have h := (appendix_A18 n hn).2
  simp only [distance,checks,ell_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    residualScale]
  exact ⟨h.1,h.2.1.trans_lt h.2.2⟩

def CheckSpace (n : ℕ) (S : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) S ≤ checks n * ell n ∧
  (∀ x ∈ orthogonal S, x ≠ 0 → distance n ≤ (binarySupport x).card) ∧
  IsCertificate 0 (orthogonal S : Set (Fin n → ZMod 2)) (fun _ => (1:ℝ) / distance n)

theorem check_space (n : ℕ) : ∃ S, CheckSpace n S := by
  by_cases hn : 1 ≤ n
  · let K := GaloisField 2 (ell n)
    let : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = 2 ^ ell n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 (ell n) (ell_pos hn).ne'
    obtain ⟨a,ha,hnz⟩ := exists_distinct_nonzero_points (K := K) n (by
      rw [hcard]; exact Nat.le_pow_clog (by decide) _)
    refine ⟨orthogonal (LinearMap.ker (powerCheckLinearMap a (checks n))), ?_⟩
    have hd : Module.finrank (ZMod 2) K = ell n := GaloisField.finrank 2 (ell_pos hn).ne'
    have hr := powerCheck_codimension_le a (checks n)
    rw [hd] at hr
    refine ⟨hr,?_,?_⟩
    · rw [orthogonal_orthogonal]
      intro x hx hne
      have hc : x ∈ powerCheckCode a (checks n) := by rw [← powerCheckLinearMap_ker]; exact hx
      exact binaryPowerChecks_min_weight a ha hnz (checks n) x hne hc
    · rw [orthogonal_orthogonal,powerCheckLinearMap_ker]
      exact powerCheckCode_uniform_certificate a ha hnz (checks n)
  · have h : n = 0 := by omega
    subst n
    refine ⟨⊥,by simp,?_,?_⟩
    · intro x _ hx
      exact False.elim (hx (Subsingleton.elim _ _))
    · exact ⟨fun i => Fin.elim0 i,fun y _ hy => False.elim (hy (Subsingleton.elim _ _))⟩

theorem CheckSpace.cost {S : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : CheckSpace n S) :
    (Module.finrank (ZMod 2) S : ℝ) +
      certificateMass (fun _ : Fin n => (1:ℝ)/distance n) ≤ 4 * residualScale n := by
  have he : certificateMass (fun _ : Fin n => (1:ℝ)/distance n) = (n:ℝ)/distance n := by
    simp [certificateMass,div_eq_mul_inv]
  rw [he]
  apply le_trans (add_le_add (Nat.cast_le.mpr h.1) le_rfl)
  by_cases hn : 1 ≤ n
  · exact (checks_cost hn).1.trans (checks_cost hn).2.le
  · have h0 : n = 0 := by omega
    subst n
    simp [ell]

theorem scale_mono {r : ℕ} (h : n ≤ r) : residualScale n ≤ residualScale r := by
  have hn : 0 ≤ Real.logb 2 ((n:ℝ)+1) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (n:ℝ)+1) (show (n:ℝ)+1 ≤ r+1 by exact_mod_cast Nat.add_le_add_right h 1)
  exact Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr h) hl hn (Nat.cast_nonneg _))

end
end PaperMath.BCH
