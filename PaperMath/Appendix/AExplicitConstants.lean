module

public import PaperMath.Common.GeometricLowerBound
public import PaperMath.Appendix.GPowerConstruction
public import PaperMath.Common.RankSumLogBounds
public import PaperMath.Appendix.ARankSums

/-!
# The explicit constants extracted in (A.17)-(A.19)

Source: final PDF, physical page 21. This file retains the particular intermediate
inequalities and ceiling choice appearing in the paper, rather than just weakening
the stronger final constants proved elsewhere.
-/

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem meanCertificate_isolation_lower {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hr : 1 ≤ Fintype.card ι) (hb : cellDeficit C ≤ (Fintype.card ι : ℝ) - 1) :
    (Fintype.card ι : ℝ) / (2 * (cellDeficit C + 2)) ≤ meanCertificate C := by
  obtain ⟨k, hk, hkr, hkb, hhalf⟩ := exists_half_isolation_size hC hr hb
  have hcount := meanCertificate_counting_bound hC k hk hkr
  have hn : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have hhalf' := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  have hrT : (Fintype.card ι : ℝ) ≤ 2 * (k : ℝ) * meanCertificate C := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith
  have hkT := mul_le_mul_of_nonneg_right hkb (meanCertificate_nonneg C)
  have hb0 := cellDeficit_nonneg hC
  apply (div_le_iff₀ (by positivity : 0 < 2 * (cellDeficit C + 2))).mpr
  nlinarith

/-- The small-deficit case of (A.17), including its strict 2 sqrt(r)/3 bound. -/
theorem appendix_A17 {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hr : 16 ≤ Fintype.card ι)
    (hb : cellDeficit C < Real.sqrt (Fintype.card ι : ℝ) / 4) :
    cellDeficit C + 2 < 3 * Real.sqrt (Fintype.card ι : ℝ) / 4 ∧
    (Fintype.card ι : ℝ) / (2 * (cellDeficit C + 2)) ≤ meanCertificate C ∧
    2 * Real.sqrt (Fintype.card ι : ℝ) / 3 < meanCertificate C := by
  have hrR : (16 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hs0 := Real.sqrt_nonneg (Fintype.card ι : ℝ)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  have hs4 : 4 ≤ Real.sqrt (Fintype.card ι : ℝ) := by nlinarith
  have hb0 := cellDeficit_nonneg hC
  have hbr : cellDeficit C ≤ (Fintype.card ι : ℝ) - 1 := by nlinarith
  have hupper : cellDeficit C + 2 < 3 * Real.sqrt (Fintype.card ι : ℝ) / 4 := by linarith
  have hbound := meanCertificate_isolation_lower hC (by omega) hbr
  have hstrict : 2 * Real.sqrt (Fintype.card ι : ℝ) / 3 <
      (Fintype.card ι : ℝ) / (2 * (cellDeficit C + 2)) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (cellDeficit C + 2))).mpr
    have hmul := mul_lt_mul_of_pos_left hupper (by linarith : 0 < Real.sqrt (Fintype.card ι : ℝ))
    nlinarith
  exact ⟨hupper, hbound, hstrict.trans_le hbound⟩

/-- The paper's explicit constant 1/4, using its small/large dimension and deficit cases. -/
theorem sqrt_quarter_le_cellObjective {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hr : 1 ≤ Fintype.card ι) :
    Real.sqrt (Fintype.card ι : ℝ) / 4 ≤ cellObjective C := by
  have hs0 := Real.sqrt_nonneg (Fintype.card ι : ℝ)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  by_cases hsmall : Fintype.card ι ≤ 16
  · have hrR : (Fintype.card ι : ℝ) ≤ 16 := by exact_mod_cast hsmall
    have hobj := one_le_cellObjective hC hr
    nlinarith
  · by_cases hb : cellDeficit C < Real.sqrt (Fintype.card ι : ℝ) / 4
    · have h := (appendix_A17 hC (by omega) hb).2.2
      have hb0 := cellDeficit_nonneg hC
      unfold cellObjective
      linarith
    · have hT := meanCertificate_nonneg C
      unfold cellObjective
      linarith

theorem sqrt_quarter_le_geometricF (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : 1 ≤ Fintype.card ι) :
    Real.sqrt (Fintype.card ι : ℝ) / 4 ≤ geometricF W :=
  sqrt_quarter_le_cellObjective (optimalCell_spec W).1.1 hr

theorem ceil_logb_two_le_self (n : ℕ) : Nat.ceil (Real.logb 2 ((n : ℝ) + 1)) ≤ n := by
  apply Nat.ceil_le.mpr
  have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_iff.mpr n.lt_two_pow_self
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  simpa [Real.logb_pow] using h

/-- The ceiling parameter in (A.18) gives the displayed 5/2 estimate. -/
theorem ceil_sqrt_linear_reciprocal_bound {n ell : ℝ} (hell : 0 < ell) (hn : ell ≤ n) :
    let t := Nat.ceil (Real.sqrt (n / ell))
    (t : ℝ) * ell + n / (2 * (t : ℝ) + 1) ≤ (5 / 2 : ℝ) * Real.sqrt (n * ell) := by
  let u := Real.sqrt (n / ell)
  let v := Real.sqrt (n * ell)
  let t := Nat.ceil u
  have hn0 : 0 ≤ n := by linarith
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = n / ell := Real.sq_sqrt (div_nonneg hn0 hell.le)
  have hv2 : v ^ 2 = n * ell := Real.sq_sqrt (mul_nonneg hn0 hell.le)
  have hum : u * ell = v := by
    have hmul := (eq_div_iff hell.ne').mp hu2
    have hmul2 := congrArg (fun q : ℝ => q * ell) hmul
    apply (sq_eq_sq₀ (mul_nonneg hu0 hell.le) hv0).mp
    nlinarith
  have huv : u * v = n := by
    rw [← hum]
    have hmul := (eq_div_iff hell.ne').mp hu2
    nlinarith
  have hEll : ell ≤ v := by nlinarith [mul_le_mul_of_nonneg_right hn hell.le]
  have hut : u ≤ (t : ℝ) := Nat.le_ceil u
  have htu : (t : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0
  have hfirst : (t : ℝ) * ell ≤ 2 * v := by
    nlinarith [mul_le_mul_of_nonneg_right htu.le hell.le]
  have hd : 0 < 2 * (t : ℝ) + 1 := by positivity
  have hsecond : n / (2 * (t : ℝ) + 1) ≤ v / 2 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right hut hv0]
  change (t : ℝ) * ell + n / (2 * (t : ℝ) + 1) ≤ (5 / 2 : ℝ) * v
  linarith

/-- All three quantitative steps in (A.18), using the paper's actual ceiling choice. -/
theorem appendix_A18 (n : ℕ) (hn : 1 ≤ n) :
    let ell : ℝ := Nat.ceil (Real.logb 2 ((n : ℝ) + 1))
    let t := Nat.ceil (Real.sqrt ((n : ℝ) / ell))
    geometricG (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤
        (t : ℝ) * ell + (n : ℝ) / (2 * (t : ℝ) + 1) ∧
    (t : ℝ) * ell + (n : ℝ) / (2 * (t : ℝ) + 1) ≤
        (5 / 2 : ℝ) * Real.sqrt ((n : ℝ) * ell) ∧
    (5 / 2 : ℝ) * Real.sqrt ((n : ℝ) * ell) ≤
        (5 * Real.sqrt 2 / 2) * Real.sqrt ((n : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ∧
    (5 * Real.sqrt 2 / 2) * Real.sqrt ((n : ℝ) * Real.logb 2 ((n : ℝ) + 1)) <
        4 * Real.sqrt ((n : ℝ) * Real.logb 2 ((n : ℝ) + 1)) := by
  let ell : ℝ := Nat.ceil (Real.logb 2 ((n : ℝ) + 1))
  let t := Nat.ceil (Real.sqrt ((n : ℝ) / ell))
  have hell : 0 < ell := ceil_logb_two_pos hn
  have helln : ell ≤ n := by
    dsimp [ell]
    exact_mod_cast ceil_logb_two_le_self n
  have hell2 : ell ≤ 2 * Real.logb 2 ((n : ℝ) + 1) := ceil_logb_two_le_double hn
  have hlog := one_le_logb_two_succ hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  refine ⟨?_, ceil_sqrt_linear_reciprocal_bound hell helln, ?_, ?_⟩
  · simpa only [ell, t, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      geometricG_top_le_powerChecks_realCeil n t
  · have hmul := mul_le_mul_of_nonneg_left hell2 hnpos.le
    have hs := Real.sqrt_le_sqrt hmul
    rw [show (n : ℝ) * (2 * Real.logb 2 ((n : ℝ) + 1)) =
      2 * ((n : ℝ) * Real.logb 2 ((n : ℝ) + 1)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hs
    nlinarith
  · have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hcoeff : 5 * Real.sqrt 2 / 2 < 4 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    exact mul_lt_mul_of_pos_right hcoeff (Real.sqrt_pos.mpr (mul_pos hnpos (by linarith)))

theorem explicit_log_constants :
    (2 : ℝ) / 3 < Real.log 2 ∧ 4 / Real.log 2 + 3 < 9 ∧ 1 / Real.log 2 < 3 / 2 := by
  have h := two_thirds_lt_log_two
  have hp : 0 < Real.log 2 := by linarith
  refine ⟨h, ?_, ?_⟩
  · have hdiv : 4 / Real.log 2 < 6 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith
  · exact (div_lt_iff₀ hp).mpr (by linarith)

/-- The numerical implication behind (A.19), to be applied to the proved rank-sum estimates. -/
theorem explicit_confidence_of_rank_estimates {R : ℕ} {phi g d Q Lambda P L : ℝ}
    (h : RankSumEstimates R phi g d Q Lambda P) (hd : 0 ≤ d)
    (hL : 9 * (d + Lambda) ≤ L) :
    max (Real.log ((R : ℝ) + 1)) (max (d + phi + 8) (P / phi)) ≤ L := by
  have hLambda : 0 ≤ Lambda := by linarith [h.eight_lt]
  have hlogpos : 0 < Real.log 2 := by linarith [two_thirds_lt_log_two]
  have hcoeff : 3 / Real.log 2 ≤ 4 / Real.log 2 := by
    apply (div_le_div_iff_of_pos_right hlogpos).mpr
    norm_num
  have hupper4 : phi ≤ d + (4 / Real.log 2) * Lambda := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hLambda
    linarith [h.comparison, h.upper]
  have hconstant := mul_le_mul_of_nonneg_right explicit_log_constants.2.1.le hLambda
  have hmiddle : d + phi + 8 ≤ L := by nlinarith [h.eight_lt]
  have hP : P / phi ≤ L := by linarith [h.P_div_le]
  have hlogFactor : Lambda / Real.log 2 ≤ (3 / 2 : ℝ) * Lambda := by
    have hmul := mul_le_mul_of_nonneg_right explicit_log_constants.2.2.le hLambda
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hmul
  have hlog : Real.log ((R : ℝ) + 1) ≤ L := by linarith [h.log_le]
  exact max_le hlog (max_le hmiddle hP)

/-- Equation (A.19) for the actual matrix and ordered blocks. Positivity of the
block widths and R≥16 are preserved; the rank-sum estimates are proved internally. -/
theorem appendix_A19 {ρ : Type*} [Fintype ρ] {m : ℕ}
    (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j : Fin m, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (L : ℝ)
    (hL : 9 * (((Fintype.card ι - A.rank : ℕ) : ℝ) + RankSums.Lambda (stageWidth stage)) ≤ L) :
    let phi := ∑ j : Fin m, geometricF (stageKnowledge (rowSpace A) stage j.val)
    let d : ℝ := (Fintype.card ι - A.rank : ℕ)
    max (Real.log ((Fintype.card ι : ℝ) + 1))
      (max (d + phi + 8) (RankSums.P (stageWidth stage) / phi)) ≤ L := by
  have h := (appendix_A_rank_deficiency_sum A stage hr hR).2
  exact explicit_confidence_of_rank_estimates h (by positivity) hL

end
end PaperMath
