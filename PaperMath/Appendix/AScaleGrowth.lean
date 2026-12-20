module

public import PaperMath.Appendix.ARankSums
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The unnumbered scalar growth observations immediately after (A.20), final PDF
physical p.22. These concern mathematical confidence scales, not running time.
-/

@[expose] public section

namespace PaperMath
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

/-- In one block with complete knowledge, the actual sufficient scale reduces
to the scalar expression used in the source. -/
theorem appendix_A_single_block_scale_identity {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ρ ι (ZMod 2)) (hA : A.rank = Fintype.card ι) :
    9 * (((Fintype.card ι - A.rank : ℕ) : ℝ) +
      RankSums.Lambda (stageWidth (fun _ : ι => (0 : Fin 1)))) =
      9 * Real.sqrt (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) + 1) := by
  simp [hA, RankSums.Lambda, stageWidth, mul_assoc]

/-- The single complete-block sufficient scale is sublinear. -/
theorem appendix_A_single_block_scale :
    (fun R : ℝ => 9 * Real.sqrt R * Real.log (R + 1)) =o[atTop] fun R => R := by
  have hlog : (fun x : ℝ => Real.log (x + 1)) =o[atTop]
      (fun x => Real.sqrt (x + 1)) := by
    simpa only [Function.comp_def, id_eq, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have hsqrt : (fun x : ℝ => Real.sqrt x) =O[atTop]
      (fun x => Real.sqrt (x + 1)) := by
    apply IsBigO.of_norm_le
    intro x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod : (fun x : ℝ => Real.log (x + 1) * Real.sqrt x) =o[atTop]
      (fun x => x + 1) := by
    refine (hlog.mul_isBigO hsqrt).congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.mul_self_sqrt (by linarith)
  have hshift : (fun x : ℝ => x + 1) =O[atTop] (fun x => x) := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    linarith
  exact ((hprod.trans_isBigO hshift).const_mul_left 9).congr_left (fun x => by ring)

/-- The same little-o claim along the actual integer block dimensions. -/
theorem appendix_A_single_block_scale_nat :
    (fun R : ℕ => 9 * Real.sqrt (R : ℝ) * Real.log ((R : ℝ) + 1)) =o[atTop]
      (fun R => (R : ℝ)) :=
  appendix_A_single_block_scale.comp_tendsto tendsto_natCast_atTop_atTop

namespace RankSums
variable {κ : Type*} [Fintype κ]

/-- Bounded positive block widths give an explicit linear upper bound for Λ. -/
theorem Lambda_le_total_mul_log (r : κ → ℕ) (k : ℕ)
    (hr : ∀ j, 1 ≤ r j) (hk : ∀ j, r j ≤ k) :
    Lambda r ≤ (∑ j, (r j : ℝ)) * Real.log ((k : ℝ) + 1) := by
  unfold Lambda
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hroot : Real.sqrt (r j : ℝ) ≤ (r j : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hr j))
  have hlog : Real.log ((r j : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (hk j) 1)
  exact mul_le_mul hroot hlog
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)

end RankSums

/-- The actual matrix rank deficiency and bounded block widths give a linear
confidence scale, with a constant depending only on the width bound. -/
theorem appendix_A_bounded_block_scale {ι ρ : Type*} [Fintype ι] [Fintype ρ] {m : ℕ}
    (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (k : ℕ)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hk : ∀ j, stageWidth stage j ≤ k) :
    9 * (((Fintype.card ι - A.rank : ℕ) : ℝ) + RankSums.Lambda (stageWidth stage)) ≤
      9 * (1 + Real.log ((k : ℝ) + 1)) * (Fintype.card ι : ℝ) := by
  have hLambda := RankSums.Lambda_le_total_mul_log (stageWidth stage) k hr hk
  have hwidth : (∑ j : Fin m, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    exact_mod_cast stageWidth_sum stage
  rw [hwidth] at hLambda
  have hd : ((Fintype.card ι - A.rank : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card ι) A.rank
  nlinarith

end
end PaperMath
