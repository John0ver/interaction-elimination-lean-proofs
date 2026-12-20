module

public import PaperMath.Common.StageLocal

/-! Averaging the first-paid-bit test back to the initial prefix. The
difference of the two expectations is used so that an abandoned path
contributes −2, never more than the value of a virtual continuation. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ) (H : Public ι) (o : List (ι × Bool))

theorem aborted_value (x : ι → ZMod 2) (h : X.P.expertAbandons (X.M.mulVec x) e H = true) :
    X.difference a e j (k+1) H o x = -2 := by
  simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,
    QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_send (x : ι → ZMod 2) (b : Bool) (ha : X.P.agent a H o = .sendBit b) :
    X.difference a e j (k+1) H o x ≤ X.difference a e j k (H ++ [.paid .agent b]) o x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    exact X.difference_ge _ _ _ _ _ _ _
  by_cases hp : X.P.parser H = .agent
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      Bool.false_eq_true,ite_false,ite_true,le_refl]
  · apply le_trans _ (X.difference_ge _ _ _ _ _ _ _)
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_receive (x : ι → ZMod 2) (ha : X.P.agent a H o = .takeExpertBit) :
    X.difference a e j (k+1) H o x ≤
      X.difference a e j k (H ++ [.paid .expert (X.P.expertBit (X.M.mulVec x) e H)]) o x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    exact X.difference_ge _ _ _ _ _ _ _
  by_cases hp : X.P.parser H = .expert
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      Bool.false_eq_true,ite_false,ite_true,le_refl]
  · apply le_trans _ (X.difference_ge _ _ _ _ _ _ _)
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_submit (x : ι → ZMod 2) (b : BlockAnswer ι) (ha : X.P.agent a H o = .submit b)
    (hj : completed H < j.val) :
    X.difference a e j (k+1) H o x ≤ X.difference a e j k (H ++ [.submitted b]) o x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    exact X.difference_ge _ _ _ _ _ _ _
  by_cases hp : b = X.answer x (completed H)
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,hj.ne,
      Bool.false_eq_true,ite_false,ite_true,le_refl]
  · apply le_trans _ (X.difference_ge _ _ _ _ _ _ _)
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,hj.ne,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_query (x : ι → ZMod 2) (i : ι) (ha : X.P.agent a H o = .query i)
    (hi : X.P.allowed H i = true) :
    X.difference a e j (k+1) H o x ≤
      ∑ b, responseMass (X.p i) (observedBits x i) b * X.difference a e j k H (o ++ [(i,b)]) x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    calc
      _ = ∑ b, responseMass (X.p i) (observedBits x i) b * (-2 : ℝ) := by
        rw [← Finset.sum_mul,responseMass_sum,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (X.difference_ge _ _ _ _ _ _ _)
          (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _)
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hi,
      Bool.false_eq_true,ite_false,ite_true,QueryTree.mean_query,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    exact le_of_eq (by congr 1; apply Finset.sum_congr rfl; intros; ring)

theorem difference_stopped (x : ι → ZMod 2)
    (ha : X.P.agent a H o = .abandon ∨ X.P.agent a H o = .stall ∨
      ∃ i, X.P.agent a H o = .query i ∧ X.P.allowed H i ≠ true) :
    X.difference a e j (k+1) H o x ≤ 0 := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    norm_num
  rcases ha with ha | ha | ⟨i,ha,hi⟩ <;>
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual, * ,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

end
end PaperMath.Observation.Experiment
