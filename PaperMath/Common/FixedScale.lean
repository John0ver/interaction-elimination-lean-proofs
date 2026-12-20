module

public import PaperMath.Appendix.K1
public import PaperMath.Theorem31

/-! F.25, F.27 and the two scales in 4.7. Aggregate the actual
geometric values and rank deficiencies over the ordered partition. -/
@[expose] public section
namespace PaperMath.FixedLesson
noncomputable section
open LinearStageExecution Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

abbrev space (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (j : Fin m) :=
  stageKnowledge (rowSpace M) stage j.val

def U (stage : ι → Fin m) : ℝ := ∑ j, residualScale (stageWidth stage j)

def deficiency (M : Matrix ρ ι (ZMod 2)) : ℝ := ((Fintype.card ι - M.rank : ℕ):ℝ)

theorem deficiency_nonneg (M : Matrix ρ ι (ZMod 2)) : 0 ≤ deficiency M := Nat.cast_nonneg _

theorem sqrt_le_scale {r : ℕ} (hr : 1 ≤ r) : Real.sqrt (r:ℝ) ≤ residualScale r :=
  Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_logb_two_succ hr))

theorem one_le_U (stage : ι → Fin m) (hr : ∀ j, 1 ≤ stageWidth stage j) (hm : 1 ≤ m) :
    1 ≤ U stage := by
  let j : Fin m := ⟨0,hm⟩
  have h : (1:ℝ) ≤ stageWidth stage j := by exact_mod_cast hr j
  apply le_trans ((Real.one_le_sqrt.mpr h).trans (sqrt_le_scale (hr j)))
  exact Finset.single_le_sum (f := fun k => residualScale (stageWidth stage k))
    (fun k _ => Real.sqrt_nonneg _) (Finset.mem_univ j)

theorem packing_sum (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    1/128 * U stage ≤ workflowG M stage := by
  rw [U, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => geometricG_packing_lower (space M stage j)

theorem residual_sum (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    1/256 * (workflowTker M stage + U stage) ≤ workflowG M stage ∧
    workflowG M stage ≤ workflowTker M stage + 3 * U stage := by
  constructor
  · rw [U,workflowTker,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (appendix_K1 (space M stage j)).2.1
  · rw [U,workflowTker,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (appendix_K1 (space M stage j)).2.2.1

theorem sum_cost (stage : ι → Fin m) (V : Spaces stage) :
    (∑ j, linearObjective (V j)) =
      ((∑ j, Module.finrank (ZMod 2) (V j) : ℕ) : ℝ) +
      (∑ j, tau 0 (orthogonal (V j) : Set ({i // (stage i).val = j.val} → ZMod 2))) := by
  simp only [linearObjective,Finset.sum_add_distrib,Nat.cast_sum]

theorem objective_lower (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (V : Spaces stage)
    (hv : ∀ j, V j ≤ space M stage j) :
    workflowG M stage ≤ ∑ j, linearObjective (V j) :=
  Finset.sum_le_sum fun j _ => geometricG_le (hv j)

theorem aggregate_deficiency [Fintype ρ] (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : Spaces stage)
    (hv : ∀ j, linearObjective (V j) ≤ (stageWidth stage j:ℝ) -
      Module.finrank (ZMod 2) (space M stage j) + 4 * residualScale (stageWidth stage j)) :
    ∑ j, linearObjective (V j) ≤ deficiency M + 4 * U stage := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hv j
  unfold space at h
  rw [Finset.sum_add_distrib,stage_rank_deficiency_sum,← Finset.mul_sum] at h
  exact h

end
end PaperMath.FixedLesson
