module

public import PaperMath.Appendix.A4
public import PaperMath.Appendix.A1Matrix
public import PaperMath.Common.GeometricLowerBound
public import PaperMath.Common.RankSumLogBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The unnumbered "Summing rank deficiencies" argument, final PDF physical p.21,
equations (A.13)--(A.16). The proved geometric constant is 3, which also implies
the paper's weaker displayed choice 4.
-/

@[expose] public section

namespace PaperMath
namespace RankSums

noncomputable section
open scoped Classical

variable {κ : Type*} [Fintype κ]

def Q (r : κ → ℕ) : ℝ := ∑ j, Real.sqrt (r j : ℝ)
def Lambda (r : κ → ℕ) : ℝ := ∑ j, Real.sqrt (r j : ℝ) * Real.log ((r j : ℝ) + 1)
def P (r : κ → ℕ) : ℝ := ∑ j, (r j : ℝ) * Real.log ((r j : ℝ) + 1)

theorem Q_nonneg (r : κ → ℕ) : 0 ≤ Q r :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

theorem Lambda_nonneg (r : κ → ℕ) : 0 ≤ Lambda r := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem sqrt_total_le_Q (r : κ → ℕ) : Real.sqrt (∑ j, (r j : ℝ)) ≤ Q r := by
  apply (Real.sqrt_le_left (Q_nonneg r)).mpr
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j => Real.sqrt (r j : ℝ))
    (fun j _ => Real.sqrt_nonneg (r j : ℝ))
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _), Q] using h

theorem log_two_mul_Q_le_Lambda (r : κ → ℕ) (hr : ∀ j, 1 ≤ r j) :
    Real.log 2 * Q r ≤ Lambda r := by
  unfold Q Lambda
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hrj := hr j
  have hlog : Real.log 2 ≤ Real.log ((r j : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ r j + 1))
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (r j : ℝ))

theorem P_le_Q_mul_Lambda (r : κ → ℕ) : P r ≤ Q r * Lambda r := by
  unfold P Q
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hterm : Real.sqrt (r j : ℝ) * Real.log ((r j : ℝ) + 1) ≤ Lambda r :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun k => Real.sqrt (r k : ℝ) * Real.log ((r k : ℝ) + 1))
      (fun k _ => mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))) hj
  have hmul := mul_le_mul_of_nonneg_left hterm (Real.sqrt_nonneg (r j : ℝ))
  simpa only [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)] using hmul

theorem P_div_le_three_Lambda (r : κ → ℕ) {phi : ℝ}
    (hphi : Q r / 3 ≤ phi) (hpos : 0 < phi) : P r / phi ≤ 3 * Lambda r := by
  apply (div_le_iff₀ hpos).mpr
  have hprod := mul_le_mul_of_nonneg_right hphi (Lambda_nonneg r)
  have hP := P_le_Q_mul_Lambda r
  nlinarith

theorem sqrt_rank_logb_le {n r : ℕ} (hn : n ≤ r) (hr : 1 ≤ r) :
    Real.sqrt ((n : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ≤
      Real.sqrt (r : ℝ) * Real.log ((r : ℝ) + 1) / Real.log 2 := by
  have hlogn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hlogr : 1 ≤ Real.logb 2 ((r : ℝ) + 1) := one_le_logb_two_succ hr
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  calc
    _ ≤ Real.sqrt ((r : ℝ) * Real.logb 2 ((r : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hn) hlog hlogn (Nat.cast_nonneg r))
    _ = Real.sqrt (r : ℝ) * Real.sqrt (Real.logb 2 ((r : ℝ) + 1)) :=
      Real.sqrt_mul (Nat.cast_nonneg r) _
    _ ≤ Real.sqrt (r : ℝ) * Real.logb 2 ((r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hlogr)) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.logb]; ring

theorem geometricG_le_width_log {ι : Type*} [Fintype ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (hr : 1 ≤ Fintype.card ι) :
    geometricG W ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
      (3 / Real.log 2) * (Real.sqrt (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) + 1)) := by
  have hn : Module.finrank (ZMod 2) W ≤ Fintype.card ι := by simpa using W.finrank_le
  have h := sqrt_rank_logb_le hn hr
  have hG := (appendix_A4 W).2.2.2
  calc
    _ ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
        3 * (Real.sqrt (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) + 1) / Real.log 2) := by linarith
    _ = _ := by ring

theorem family_geometric_bounds (ι : κ → Type*) [∀ j, Fintype (ι j)]
    (W : ∀ j, Submodule (ZMod 2) (ι j → ZMod 2))
    (hr : ∀ j, 1 ≤ Fintype.card (ι j)) :
    (∑ j, geometricF (W j)) ≤ ∑ j, geometricG (W j) ∧
    (∑ j, geometricG (W j)) ≤
      (∑ j, ((Fintype.card (ι j) : ℝ) - (Module.finrank (ZMod 2) (W j) : ℝ))) +
      (3 / Real.log 2) * Lambda (fun j => Fintype.card (ι j)) ∧
    Q (fun j => Fintype.card (ι j)) / 3 ≤ ∑ j, geometricF (W j) := by
  refine ⟨Finset.sum_le_sum (fun j _ => geometricF_le_geometricG (W j)), ?_, ?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => geometricG_le_width_log (W j) (hr j))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Lambda] using h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => sqrt_third_le_geometricF (W j) (hr j))
    rw [← Finset.mul_sum] at h
    simpa only [Q, one_div_mul_eq_div] using h

theorem log_total_le_Lambda (r : κ → ℕ) (hr : ∀ j, 1 ≤ r j)
    (hR : 1 ≤ ∑ j, r j) :
    Real.log ((∑ j, (r j : ℝ)) + 1) ≤ Lambda r / Real.log 2 := by
  have hR' : (1 : ℝ) ≤ ∑ j, (r j : ℝ) := by exact_mod_cast hR
  calc
    _ ≤ Real.sqrt (∑ j, (r j : ℝ)) := log_one_add_le_sqrt hR'
    _ ≤ Q r := sqrt_total_le_Q r
    _ ≤ Lambda r / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by
        simpa only [mul_comm] using log_two_mul_Q_le_Lambda r hr)

theorem eight_lt_three_Lambda (r : κ → ℕ) (hr : ∀ j, 1 ≤ r j)
    (hR : 16 ≤ ∑ j, r j) : 8 < 3 * Lambda r := by
  have hR' : (16 : ℝ) ≤ ∑ j, (r j : ℝ) := by exact_mod_cast hR
  have hs := Real.sqrt_le_sqrt hR'
  norm_num at hs
  have hQ : 4 ≤ Q r := hs.trans (sqrt_total_le_Q r)
  have hLambda := log_two_mul_Q_le_Lambda r hr
  have hmul := mul_le_mul_of_nonneg_left hQ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith [two_thirds_lt_log_two]

end
end RankSums

/-- The inequalities (A.14)--(A.16), with the proved constants 3 and 1/3. -/
structure RankSumEstimates (R : ℕ) (phi g d Q Lambda P : ℝ) : Prop where
  comparison : phi ≤ g
  upper : g ≤ d + (3 / Real.log 2) * Lambda
  lower : Q / 3 ≤ phi
  phi_pos : 0 < phi
  P_le : P ≤ Q * Lambda
  P_div_le : P / phi ≤ 3 * Lambda
  sqrt_le : Real.sqrt (R : ℝ) ≤ Q
  Lambda_lower : Real.log 2 * Q ≤ Lambda
  log_le : Real.log ((R : ℝ) + 1) ≤ Lambda / Real.log 2
  eight_lt : 8 < 3 * Lambda

noncomputable section
open scoped Classical

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] {m : ℕ}

/-- The block widths in (A.13), for the ordered partition used in A.1. -/
def stageWidth (stage : ι → Fin m) (j : Fin m) : ℕ :=
  Fintype.card {i // (stage i).val = j.val}

omit [Fintype ρ] in
/-- The blocks partition all coordinates; this identity is proved, not assumed. -/
theorem stageWidth_sum (stage : ι → Fin m) : ∑ j, stageWidth stage j = Fintype.card ι := by
  let e : (Σ j : Fin m, {i // (stage i).val = j.val}) ≃ ι :=
    { toFun := fun p => p.2.val
      invFun := fun i => ⟨stage i, ⟨i, rfl⟩⟩
      left_inv := by
        rintro ⟨j, i, hi⟩
        have h : stage i = j := Fin.ext hi
        subst j
        rfl
      right_inv := fun i => rfl }
  simpa only [Fintype.card_sigma, stageWidth] using Fintype.card_congr e

/-- The sum of block rank deficiencies equals the actual matrix deficiency. -/
theorem stage_rank_deficiency_sum (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    (∑ j : Fin m, ((stageWidth stage j : ℝ) -
      (Module.finrank (ZMod 2) (stageKnowledge (rowSpace A) stage j.val) : ℝ))) =
      ((Fintype.card ι - A.rank : ℕ) : ℝ) := by
  have hrank : (∑ j : Fin m, Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace A) stage j.val)) = A.rank := by
    calc
      _ = ∑ j ∈ Finset.range m, Module.finrank (ZMod 2)
          (stageKnowledge (rowSpace A) stage j) := by
        convert Fin.sum_univ_eq_sum_range (fun j => Module.finrank (ZMod 2)
          (stageKnowledge (rowSpace A) stage j)) m using 1
      _ = _ := A1_dimension_sum A stage
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    stageWidth_sum stage, hrank, Nat.cast_sub A.rank_le_card_width]

/-- Full unnumbered rank-deficiency summation unit, equations (A.13)--(A.16).
The matrix rank identity and partition cardinality are proved above. In
particular no rank-deficiency summation premise is required from the caller. -/
theorem appendix_A_rank_deficiency_sum (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j : Fin m, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι) :
    let r := stageWidth stage
    let phi := ∑ j : Fin m, geometricF (stageKnowledge (rowSpace A) stage j.val)
    let g := ∑ j : Fin m, geometricG (stageKnowledge (rowSpace A) stage j.val)
    let d : ℝ := (Fintype.card ι - A.rank : ℕ)
    (∑ j : Fin m, ((r j : ℝ) -
      (Module.finrank (ZMod 2) (stageKnowledge (rowSpace A) stage j.val) : ℝ))) = d ∧
    RankSumEstimates (Fintype.card ι) phi g d
      (RankSums.Q r) (RankSums.Lambda r) (RankSums.P r) := by
  dsimp only
  have hwidth : (∑ j : Fin m, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    exact_mod_cast stageWidth_sum stage
  have hsum := RankSums.family_geometric_bounds
    (fun j : Fin m => {i // (stage i).val = j.val})
    (fun j => stageKnowledge (rowSpace A) stage j.val) hr
  have hsqrt : Real.sqrt (Fintype.card ι : ℝ) ≤ RankSums.Q (stageWidth stage) := by
    rw [← hwidth]
    exact RankSums.sqrt_total_le_Q _
  have hpos : 0 < ∑ j : Fin m, geometricF (stageKnowledge (rowSpace A) stage j.val) := by
    have hR0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
    have hroot := Real.sqrt_pos_of_pos hR0
    have hlower := hsum.2.2
    change RankSums.Q (stageWidth stage) / 3 ≤ _ at hlower
    linarith
  refine ⟨stage_rank_deficiency_sum A stage, ?_⟩
  refine {
    comparison := hsum.1
    upper := ?_
    lower := hsum.2.2
    phi_pos := hpos
    P_le := RankSums.P_le_Q_mul_Lambda _
    P_div_le := RankSums.P_div_le_three_Lambda _ hsum.2.2 hpos
    sqrt_le := hsqrt
    Lambda_lower := RankSums.log_two_mul_Q_le_Lambda _ hr
    log_le := ?_
    eight_lt := RankSums.eight_lt_three_Lambda _ hr (by rw [stageWidth_sum]; exact hR) }
  · have h := hsum.2.1
    change (∑ j : Fin m, geometricG (stageKnowledge (rowSpace A) stage j.val)) ≤
      (∑ j : Fin m, ((stageWidth stage j : ℝ) -
        (Module.finrank (ZMod 2) (stageKnowledge (rowSpace A) stage j.val) : ℝ))) +
      (3 / Real.log 2) * RankSums.Lambda (stageWidth stage) at h
    rw [stage_rank_deficiency_sum] at h
    exact h
  · have h := RankSums.log_total_le_Lambda (stageWidth stage) hr
      (by rw [stageWidth_sum]; omega)
    simpa only [hwidth] using h

end
end PaperMath
