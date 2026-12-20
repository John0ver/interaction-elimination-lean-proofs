module

public import PaperMath.Common.StageFee
public import PaperMath.Appendix.B3
public import PaperMath.Appendix.E1Upper

/-! Proposition B.6 and (B.59). Use a finite-slice entropy estimate and
a direct likelihood charge, avoiding any regular conditional probability
hypothesis on the private spaces. The upper witness is appendix_B6_upper. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open LinearStageExecution
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  {R δ L γ w K : ℝ}

theorem small_error_B6 (hr : 16 ≤ R) (hd : 0 < δ)
    (hL : 8 * Real.log (R+1) ≤ Real.log (1/δ)) :
    0 < Real.log (1/δ) ∧ δ ≤ 1/1024 ∧ Real.exp (Real.log (1/δ)/2) * δ ≤ 1/1024 := by
  have h17 := Real.log_le_log (by norm_num : (0:ℝ) < 17) (show 17 ≤ R+1 by linarith)
  have hl : 0 < Real.log (1/δ) := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 17)]
  have he : (1024:ℝ) ≤ Real.exp (Real.log (1/δ)/2) := by
    have h := Real.exp_le_exp.mpr (show (4:ℕ) * Real.log 17 ≤ Real.log (1/δ)/2 by
      push_cast; linarith)
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)] at h
    exact le_trans (by norm_num) h
  have eq : Real.exp (Real.log (1/δ)/2) * δ * Real.exp (Real.log (1/δ)/2) = 1 := by
    rw [mul_right_comm,← Real.exp_add,add_halves,Real.exp_log (by positivity)]
    field_simp
  have h : Real.exp (Real.log (1/δ)/2) * δ ≤ 1/1024 := by
    rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq eq
  exact ⟨hl,le_trans (le_mul_of_one_le_left hd.le (by linarith)) h,h⟩

theorem B6_numeric (hr : 16 ≤ R) (hm : (m:ℝ) ≤ R) (hg : 0 < γ)
    (hd : δ ≤ 1/1024) (he : Real.exp (L/2) * δ ≤ 1/1024)
    (h : 10 * (γ * R * (1 - δ) - 8 * K) - 20 * γ * Real.exp (L/2) * (m:ℝ) * δ ≤
      γ * (1 + (m:ℝ)/32 + 9 * R)) :
    γ * R / 2^17 ≤ K := by
  have hr0 : 0 < R := by linarith
  linarith only [h,mul_le_mul_of_nonneg_left hd (mul_nonneg hg.le hr0.le),
    mul_le_mul_of_nonneg_left he (mul_nonneg hg.le (Nat.cast_nonneg m)),
    mul_le_mul_of_nonneg_left hm hg.le,mul_le_mul_of_nonneg_left hr hg.le,hg]

theorem workflowG_le_card (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    workflowG M stage ≤ (Fintype.card ι : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ =>
    geometricG_le_card (stageKnowledge (rowSpace M) stage j.val))
  change workflowG M stage ≤ ∑ j : Fin m, (stageWidth stage j : ℝ) at h
  simpa only [← Nat.cast_sum,stageWidth_sum] using h

theorem appendix_B59 (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hb : ∀ j, stageWidth stage j ≤ 4) :
    (Fintype.card ι:ℝ)/4 ≤ m ∧ (m:ℝ) ≤ workflowPhi M stage ∧
      workflowPhi M stage ≤ workflowG M stage ∧ workflowG M stage ≤ (Fintype.card ι:ℝ) := by
  refine ⟨?_,blocks_le_phi M stage hr,E1Upper.phi_le_workflowG M stage,workflowG_le_card M stage⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [stageWidth_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast h

namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ A E m} (C : X.Ledger)

/-- The lower bound holds before taking an infimum over admissible policies.
No upper price bound or assumption on the rank of the record is needed. -/
theorem appendix_B6_lower (hr : ∀ j, 1 ≤ stageWidth X.stage j)
    (hb : ∀ j, stageWidth X.stage j ≤ 4) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    γ * Fintype.card ι / 2^17 ≤ K := by
  have hr' : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast hR
  have hm : (m:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (D2.block_count_bounds X.stage hr (by omega)).2
  obtain ⟨hl,hd',he⟩ := small_error_B6 hr' hd hL
  exact B6_numeric hr' hm hg hd' he
    (C.averaged_fee hl (by linarith) hm hb hw hg hprice hK hrisk)

end Experiment.Ledger
end
end PaperMath.Observation
