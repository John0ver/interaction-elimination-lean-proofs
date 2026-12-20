module

public import PaperMath.Common.CappedGeometricPlan
public import PaperMath.Common.CappedLinearPlan
public import PaperMath.Appendix.E1Upper

/-! With the acquisition inequality stated separately, both procedures
can use the same cell estimates throughout the two confidence branches.
In each case the deterministic cap and expected fee concern the same law. -/
@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance stateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

namespace D2
theorem with_cap (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : w * Real.log (1 / delta) ≤ 2 * gamma)
    (hL : Real.log ((Fintype.card ι:ℝ) + 1) ≤ Real.log (1/delta))
    (hP : RankSums.P (stageWidth stage) ≤ 16 * Real.log (1/delta) * workflowPhi A stage) :
    ∃ D : InitialProcedure A stage delta w gamma, ∀ label s, (D.calls label s:ℝ) ≤
      Fintype.card ι * C2.observationRate (Fintype.card ι) (Real.log (1/delta)) := by
  have hR1 : 1 ≤ Fintype.card ι := by omega
  obtain ⟨hm, hmR⟩ := block_count_bounds stage hr hR1
  have hphi := one_le_workflowPhi A stage hr hm
  obtain ⟨P,hc⟩ := GeometricStageExecution.capped_plan A stage hr hR hm hmR p hp hd hL
  refine ⟨{ bits := fun j => (P.lesson j).bits
            encode := P.encode
            Sample := P.Record
            sampleFintype := fun _ => inferInstance
            law := fun x => P.recordLaw (P.encode (A.mulVec x)) x
            output := P.recordOutput
            calls := P.recordCalls
            failed := P.recordFailure
            cap := fun label => Classical.choose (P.record_cap label)
            calls_cap := fun label => Classical.choose_spec (P.record_cap label)
            law_nonneg := fun x => P.recordLaw_nonneg _ x
            law_sum := fun x => P.recordLaw_sum _ x
            bit_bound := P.total_bits
            chain_risk := P.record_risk hm
            output_risk := P.record_output_risk hm
            expected_fee := ?_ },hc⟩
  intro x
  have he := mul_le_mul_of_nonneg_left (P.record_expected_calls x) hw
  have hb := mul_le_mul_of_nonneg_left P.total_bits hg
  have hscalar := D2Fee.geometric_branch hR1 hphi hP hw hg hprice
  rw [sum_stage_bounds A stage delta hR1] at he
  have heq : (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
      (gamma * ((∑ j, (P.lesson j).bits : ℕ) : ℝ) +
        w * (P.recordCalls (P.encode (A.mulVec x)) s : ℝ))) =
      gamma * ((∑ j, (P.lesson j).bits : ℕ) : ℝ) +
        w * (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
          (P.recordCalls (P.encode (A.mulVec x)) s : ℝ)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.recordLaw_sum, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq]
  change _ ≤ (10 + 38 * 2 ^ 34 : ℝ) * gamma * workflowPhi A stage
  nlinarith
end D2

namespace E1Upper
open LinearStageExecution
theorem with_cap (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : w * Real.log (1 / delta) ≤ 2 * gamma)
    (hL : Real.log ((Fintype.card ι:ℝ) + 1) ≤ Real.log (1/delta))
    (hP : RankSums.P (stageWidth stage) ≤ 16 * Real.log (1/delta) * workflowG A stage) :
    ∃ D : FixedLinearProcedure A stage delta w gamma, ∀ label s, (D.calls label s:ℝ) ≤
      Fintype.card ι * C2.observationRate (Fintype.card ι) (Real.log (1/delta)) := by
  have hR1 : 1 ≤ Fintype.card ι := by omega
  obtain ⟨hm, hmR⟩ := D2.block_count_bounds stage hr hR1
  have hphi := D2.one_le_workflowPhi A stage hr hm
  have hG := hphi.trans (phi_le_workflowG A stage)
  have hL0 := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  obtain ⟨P,hc⟩ := LinearStageExecution.capped_plan A stage (selectedV A stage)
    (fun _ => (optimalSubspace_spec _).1) hr hR hm hmR p hp hd hL
  refine ⟨{ bits := fun j => Module.finrank (ZMod 2) (selectedV A stage j)
            matrix := P.lesson.matrix
            matrix_independent := P.lesson.matrix_independent
            matrix_legal := P.lesson.matrix_legal
            matrix_rank := P.lesson.matrix_rank
            recordMap := P.lesson.recordMap
            record_factorization := P.lesson.record_factorization
            encode := P.encode
            prescribed := fun _ _ _ => rfl
            Sample := P.Record
            sampleFintype := fun _ => inferInstance
            law := fun x => P.recordLaw (P.encode (A.mulVec x)) x
            output := P.recordOutput
            calls := P.recordCalls
            failed := P.recordFailure
            cap := fun label => Classical.choose (P.record_cap label)
            calls_cap := fun label => Classical.choose_spec (P.record_cap label)
            law_nonneg := fun x => P.recordLaw_nonneg _ x
            law_sum := fun x => P.recordLaw_sum _ x
            bit_bound := sum_dimensions_le A stage
            chain_risk := P.record_risk hm
            output_risk := P.record_output_risk hm
            expected_fee := ?_ },hc⟩
  intro x
  have he := mul_le_mul_of_nonneg_left (P.record_expected_calls x) hw
  have hb := mul_le_mul_of_nonneg_left (sum_dimensions_le A stage) hg
  have hscalar := D2Fee.geometric_branch hR1 hG hP hw hg hprice
  rw [sum_stage_bounds A stage delta hR1] at he
  have ht := mul_le_mul_of_nonneg_left (sum_tau_le A stage) hL0
  have hLG : 0 ≤ Real.log (1 / delta) * workflowG A stage := mul_nonneg hL0 (by linarith)
  have hcost : w * ((2 ^ 34 : ℝ) * (Real.log (1 / delta) * (∑ j, stageTau A stage j) +
      RankSums.P (stageWidth stage) + Real.log (1 / delta) / (Fintype.card ι : ℝ) ^ 2)) ≤
      (2 ^ 34 : ℝ) * w * (2 * Real.log (1 / delta) * workflowG A stage +
        RankSums.P (stageWidth stage) + Real.log (1 / delta) / (Fintype.card ι : ℝ) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (2 ^ 34 : ℝ) * w by positivity)
    nlinarith
  have heq : (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
      (gamma * ((∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) : ℝ) +
        w * (P.recordCalls (P.encode (A.mulVec x)) s : ℝ))) =
      gamma * ((∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) : ℝ) +
        w * (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
          (P.recordCalls (P.encode (A.mulVec x)) s : ℝ)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.recordLaw_sum, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq]
  change _ ≤ (10 + 38 * 2 ^ 34 : ℝ) * gamma * workflowG A stage
  nlinarith [mul_nonneg hg (show 0 ≤ workflowG A stage by linarith)]
end E1Upper

end
end PaperMath
