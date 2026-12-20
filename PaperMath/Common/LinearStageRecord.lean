module

public import PaperMath.Common.LinearStageExecution

/-! Explicit observed records for the E.1 protocol. Both the paid-call count
and the submitted, padded output are functions of this record alone. -/
@[expose] public section
namespace PaperMath.LinearStageExecution
open PaperMath.GeometricStageExecution
noncomputable section
open scoped Classical
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance recordStateDecidableEq : DecidableEq (ι → ZMod 2) := Classical.decEq _
namespace Plan
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {delta : ℝ} {V : Spaces stage}

abbrev Record (P : Plan A stage delta V) (labels : P.Labels) := P.Tape labels × (Fin m → Bool)

/-- After a failed submission all later feedback is immaterial. This version
records whether the submitted prefix remains correct. -/
def feedback (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) (j : Fin m) : Bool :=
  decide (P.run labels w (j.val + 1) = knownPrefix stage x (j.val + 1))

theorem feedback_true_iff (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) (j : Fin m) :
    P.feedback labels x w j = true ↔ P.run labels w (j.val + 1) = knownPrefix stage x (j.val + 1) :=
  Eq.to_iff decide_eq_true_eq

theorem feedback_false_iff (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) (j : Fin m) :
    P.feedback labels x w j = false ↔ P.run labels w (j.val + 1) ≠ knownPrefix stage x (j.val + 1) :=
  decide_eq_false_iff_not

def recordLaw (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (record : P.Record labels) : ℝ :=
  if record.2 = P.feedback labels x record.1 then
    FiniteStageChain.weight (P.tapeLaw labels x) record.1 else 0

def recordFailure (P : Plan A stage delta V) (labels : P.Labels) (record : P.Record labels) : Prop :=
  ∃ j, record.2 j = false

def recordCalls (P : Plan A stage delta V) (labels : P.Labels) (record : P.Record labels) : ℕ :=
  ∑ j, if (∀ i : Fin m, i < j → record.2 i = true) then
    P.calls labels j (P.run labels record.1 j.val) (record.1 j (P.run labels record.1 j.val)) else 0

/-- Only reached blocks have submissions; coordinates in later blocks are padded. -/
def recordOutput (P : Plan A stage delta V) (labels : P.Labels) (record : P.Record labels) : ι → ZMod 2 :=
  fun i => if (∀ j : Fin m, j < stage i → record.2 j = true) then
    P.run labels record.1 ((stage i).val + 1) i else 0

theorem recordLaw_expect (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (f : P.Record labels → ℝ) :
    (∑ r, P.recordLaw labels x r * f r) =
      FiniteStageChain.expect (P.tapeLaw labels x)
        (fun w => f (w, P.feedback labels x w)) := by
  rw [Fintype.sum_prod_type]
  unfold recordLaw FiniteStageChain.expect
  apply Finset.sum_congr rfl
  intro w _
  simp

theorem recordLaw_nonneg (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (r : P.Record labels) : 0 ≤ P.recordLaw labels x r := by
  unfold recordLaw
  split_ifs
  · exact FiniteStageChain.weight_nonneg (P.tapeLaw_nonneg labels x) _
  · exact le_rfl

theorem recordLaw_sum (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2) :
    ∑ r, P.recordLaw labels x r = 1 := by
  have h := P.recordLaw_expect labels x (fun _ => 1)
  simpa only [mul_one, FiniteStageChain.expect,
    FiniteStageChain.weight_sum (P.tapeLaw_sum labels x)] using h

theorem feedback_failure_iff (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) :
    P.recordFailure labels (w, P.feedback labels x w) ↔ P.failure labels x w := by
  change (∃ j, P.feedback labels x w j = false) ↔ ∃ j, _
  simp_rw [feedback_false_iff]
  rfl

theorem feedback_calls_eq (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) :
    P.recordCalls labels (w, P.feedback labels x w) = P.paidCalls labels x w := by
  unfold recordCalls paidCalls FiniteAdaptiveChain.actualCalls
  apply Finset.sum_congr rfl
  intro j _
  have he : (∀ i : Fin m, i < j → P.feedback labels x w i = true) ↔
      FiniteAdaptiveChain.actualReached (P.step labels) 0 (knownPrefix stage x) w j.val := by
    change (∀ i : Fin m, i.val < j.val → P.feedback labels x w i = true) ↔ ∀ i : Fin m, i.val < j.val → _
    simp_rw [feedback_true_iff]
    rfl
  by_cases h : ∀ i : Fin m, i < j → P.feedback labels x w i = true
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun hr => h (he.mpr hr))]

theorem record_risk (P : Plan A stage delta V) (hm : 1 ≤ m) (x : ι → ZMod 2) :
    (∑ r, P.recordLaw (P.encode (A.mulVec x)) x r *
      if P.recordFailure (P.encode (A.mulVec x)) r then 1 else 0) ≤ delta := by
  rw [P.recordLaw_expect]
  simp_rw [P.feedback_failure_iff]
  exact P.risk hm x

theorem record_expected_calls (P : Plan A stage delta V) (x : ι → ZMod 2) :
    (∑ r, P.recordLaw (P.encode (A.mulVec x)) x r *
      (P.recordCalls (P.encode (A.mulVec x)) r : ℝ)) ≤ ∑ j, Bound A stage delta j V := by
  rw [P.recordLaw_expect]
  simp_rw [P.feedback_calls_eq]
  exact P.expected_calls x

theorem record_cap (P : Plan A stage delta V) (labels : P.Labels) :
    ∃ cap : ℕ, ∀ r, P.recordCalls labels r ≤ cap := by
  refine ⟨∑ j, ∑ y, (P.execute j (labels j) y).cap, ?_⟩
  intro r
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact ((P.execute j (labels j) (P.run labels r.1 j.val)).calls_cap _).trans
      (Finset.single_le_sum (f := fun y => (P.execute j (labels j) y).cap)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · exact Nat.zero_le _

theorem output_eq_of_no_failure (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) (h : ¬ P.recordFailure labels (w, P.feedback labels x w)) :
    P.recordOutput labels (w, P.feedback labels x w) = x := by
  have hg (j : Fin m) : P.feedback labels x w j = true := by
    cases hf : P.feedback labels x w j
    · exact False.elim (h ⟨j, hf⟩)
    · rfl
  funext i
  have he := (P.feedback_true_iff labels x w (stage i)).mp (hg (stage i))
  have hx := congrFun he i
  simpa [recordOutput, hg, knownPrefix] using hx

theorem record_output_risk (P : Plan A stage delta V) (hm : 1 ≤ m) (x : ι → ZMod 2) :
    (∑ r, P.recordLaw (P.encode (A.mulVec x)) x r *
      if P.recordOutput (P.encode (A.mulVec x)) r = x then 0 else 1) ≤ delta := by
  rw [P.recordLaw_expect]
  apply le_trans _ (P.risk hm x)
  apply FiniteStageChain.expect_mono (P.tapeLaw_nonneg _ x)
  intro w
  by_cases h : P.recordFailure (P.encode (A.mulVec x)) (w, P.feedback (P.encode (A.mulVec x)) x w)
  · have hf := (P.feedback_failure_iff _ x w).mp h
    simp only [ite_eq_left hf]
    split_ifs <;> norm_num
  · rw [ite_eq_left (P.output_eq_of_no_failure _ x w h)]
    split_ifs <;> norm_num

end Plan
end
end PaperMath.LinearStageExecution
