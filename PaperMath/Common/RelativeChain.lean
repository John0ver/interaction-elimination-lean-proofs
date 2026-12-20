module

public import PaperMath.Common.LinearCharges
public import PaperMath.Common.StageObservationCap

/-! Composition for a specified mass at each stage. The next observation law uses the submitted prefix. All fees stop at the first failure. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open GeometricStageExecution
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
set_option maxHeartbeats 1000000

local instance stateDec : DecidableEq (ι → ZMod 2) := Classical.decEq _

def quota (stage : ι → Fin m) (δ : ℝ) (t : Fin m → ℝ) (j : Fin m) :=
  FiniteCellExecution.callBound (stageWidth stage j) (Fintype.card ι)
    (t j) (Real.log (1/δ))

theorem quota_sum (stage : ι → Fin m) (t : Fin m → ℝ)
    (δ : ℝ) (hR : 1 ≤ Fintype.card ι) :
    (∑ j, quota stage δ t j) = (2^34:ℝ) *
      (Real.log (1/δ) * (∑ j, t j) + RankSums.P (stageWidth stage) +
       Real.log (1/δ) / (Fintype.card ι:ℝ)^2) := by
  have hR0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hwidth : (∑ j, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    rw [← Nat.cast_sum, stageWidth_sum]
  unfold quota FiniteCellExecution.callBound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hwidth]
  change (2^34:ℝ) * ((∑ j, t j) * Real.log (1/δ) + RankSums.P (stageWidth stage) + _) = _
  rw [mul_comm ((∑ j, t j))]
  congr 1
  field_simp [hR0]

structure Chain (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (δ : ℝ)
    (V : LinearStageExecution.Spaces stage) (t : Fin m → ℝ) where
  lesson : LinearStageLessons.Data A stage V
  execute : ∀ j label y, FiniteCellExecution (lesson.cell j label y) (δ / m) (quota stage δ t j)
  cap : ∀ j label y s, ((execute j label y).calls s : ℝ) ≤
    stageWidth stage j * C2.observationRate (Fintype.card ι) (Real.log (1/δ))

namespace Chain
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {delta : ℝ}
  {V : LinearStageExecution.Spaces stage} {t : Fin m → ℝ}

abbrev Labels (_P : Chain A stage delta V t) := ∀ j, Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2

/-- The encoder is a function of the expert record, before any
observations or submitted answers are available. -/
def encode (P : Chain A stage delta V t) (record : ρ → ZMod 2) : P.Labels :=
  fun j k => P.lesson.recordMap record ⟨j, k⟩

abbrev Sample (P : Chain A stage delta V t) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2) :=
  (P.execute j (labels j) y).Sample

instance sampleFintype (P : Chain A stage delta V t) (labels : P.Labels) (j : Fin m)
    (y : ι → ZMod 2) : Fintype (P.Sample labels j y) :=
  (P.execute j (labels j) y).sampleFintype

def step (P : Chain A stage delta V t) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2)
    (s : P.Sample labels j y) : ι → ZMod 2 :=
  update stage j y ((P.execute j (labels j) y).output s)

def calls (P : Chain A stage delta V t) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2)
    (s : P.Sample labels j y) : ℕ := (P.execute j (labels j) y).calls s

def law (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) (s : P.Sample labels j y) : ℝ :=
  (P.execute j (labels j) y).law (currentRestriction stage j.val x) s

abbrev Tape (P : Chain A stage delta V t) (labels : P.Labels) :=
  ∀ j, FiniteAdaptiveChain.Table (P.Sample labels) j

abbrev tapeLaw (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) := FiniteAdaptiveChain.tableWeight (P.law labels x j)

def run (P : Chain A stage delta V t) (labels : P.Labels) (w : P.Tape labels) : ℕ → (ι → ZMod 2) :=
  FiniteAdaptiveChain.run (P.step labels) 0 w

def failure (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) : Prop :=
  FiniteAdaptiveChain.actualFailure (P.step labels) 0 (knownPrefix stage x) w

def paidCalls (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) : ℕ :=
  FiniteAdaptiveChain.actualCalls (P.step labels) (P.calls labels) 0 (knownPrefix stage x) w

theorem law_nonneg (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) (s : P.Sample labels j y) : 0 ≤ P.law labels x j y s :=
  (P.execute j (labels j) y).law_nonneg _ _

theorem law_sum (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) : ∑ s, P.law labels x j y s = 1 :=
  (P.execute j (labels j) y).law_sum _

theorem tapeLaw_nonneg (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (w : FiniteAdaptiveChain.Table (P.Sample labels) j) :
    0 ≤ P.tapeLaw labels x j w :=
  FiniteAdaptiveChain.tableWeight_nonneg (P.law_nonneg labels x j) w

theorem tapeLaw_sum (P : Chain A stage delta V t) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) : ∑ w, P.tapeLaw labels x j w = 1 :=
  FiniteAdaptiveChain.tableWeight_sum (β := P.Sample labels) (j := j) (P.law_sum labels x j)

theorem correct_cell_contains (P : Chain A stage delta V t) (x : ι → ZMod 2) (j : Fin m) :
    currentRestriction stage j.val x ∈
      P.lesson.cell j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val) := by
  unfold encode
  rw [P.lesson.record_factorization]
  exact P.lesson.correct_prefix_contains j x _ (prefix_correct stage x j.val)
theorem risk (P : Chain A stage delta V t) (hm : 1 ≤ m) (x : ι → ZMod 2) :
    FiniteStageChain.expect (P.tapeLaw (P.encode (A.mulVec x)) x)
      (fun w => if P.failure (P.encode (A.mulVec x)) x w then 1 else 0) ≤ delta := by
  have h := FiniteAdaptiveChain.actual_risk_le_sum (β := P.Sample (P.encode (A.mulVec x)))
    (P.step (P.encode (A.mulVec x))) 0 (knownPrefix stage x) (prefix_zero stage x).symm
    (P.law (P.encode (A.mulVec x)) x) (P.law_nonneg _ x) (P.law_sum _ x)
    (fun _ => delta / (m : ℝ)) (fun j => ?_)
  · have hsum : (∑ _j : Fin m, delta / (m : ℝ)) = delta := by
      simp [mul_div_cancel₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))]
    rw [hsum] at h
    exact h
  · have hr := (P.execute j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val)).risk _
      (P.correct_cell_contains x j)
    apply le_trans (le_of_eq ?_) hr
    apply Finset.sum_congr rfl
    intro s _
    by_cases ho : (P.execute j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val)).output s =
        currentRestriction stage j.val x
    · have hs : P.step (P.encode (A.mulVec x)) j (knownPrefix stage x j.val) s =
          knownPrefix stage x (j.val + 1) := (update_prefix_iff stage j x _).mpr ho
      rw [ite_eq_left ho, ite_eq_left hs]
      rfl
    · have hs : ¬ P.step (P.encode (A.mulVec x)) j (knownPrefix stage x j.val) s =
          knownPrefix stage x (j.val + 1) := fun he => ho ((update_prefix_iff stage j x _).mp he)
      rw [ite_eq_right ho, ite_eq_right hs]
      rfl

theorem expected_calls (P : Chain A stage delta V t) (x : ι → ZMod 2) :
    FiniteStageChain.expect (P.tapeLaw (P.encode (A.mulVec x)) x)
      (fun w => (P.paidCalls (P.encode (A.mulVec x)) x w : ℝ)) ≤
      ∑ j, quota stage delta t j := by
  apply FiniteAdaptiveChain.actual_expected_calls_le_sum (β := P.Sample (P.encode (A.mulVec x)))
    (P.step (P.encode (A.mulVec x))) (P.calls (P.encode (A.mulVec x))) 0
    (knownPrefix stage x) (prefix_zero stage x).symm
    (P.law (P.encode (A.mulVec x)) x) (P.law_nonneg _ x) (P.law_sum _ x)
  intro j
  exact (P.execute j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val)).expected_calls _
    (P.correct_cell_contains x j)


theorem path (P : Chain A stage delta V t) (hR : 16 ≤ Fintype.card ι)
    (hL : 0 ≤ Real.log (1/delta)) (labels : P.Labels) (x : ι → ZMod 2) (w : P.Tape labels) :
    (P.paidCalls labels x w:ℝ) ≤ Fintype.card ι *
      C2.observationRate (Fintype.card ι) (Real.log (1/delta)) := by
  let c := C2.observationRate (Fintype.card ι) (Real.log (1/delta))
  have hc := C2.observationRate_nonneg hR hL
  change (_:ℝ) ≤ Fintype.card ι * c
  rw [paidCalls,FiniteAdaptiveChain.actualCalls,Nat.cast_sum,← stageWidth_sum stage,
    Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact P.cap j (labels j) _ _
  · rw [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hc

end Chain

end
end PaperMath.Relative
