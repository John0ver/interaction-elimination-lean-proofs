module

public import PaperMath.Common.LinearStageLessons
public import PaperMath.Common.GeometricStageExecution

/-! Genuine C.2 execution of fixed-linear affine cells. The inherited adaptive
chain proof is reused; no nonlinear cover is used to select the initial labels. -/
@[expose] public section
namespace PaperMath
namespace LinearStageExecution
noncomputable section
open scoped Classical
open GeometricStageExecution
set_option maxHeartbeats 1000000
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance linearStateDecidableEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

def selectedV (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (j : Fin m) :=
  optimalSubspace (stageKnowledge (rowSpace A) stage j.val)

abbrev Spaces (stage : ι → Fin m) :=
  ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2)

def stageTau (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (j : Fin m)
    (V : Spaces stage := selectedV A stage) : ℝ :=
  tau 0 (orthogonal (V j) : Set ({i // (stage i).val = j.val} → ZMod 2))

def workflowG (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) : ℝ :=
  ∑ j : Fin m, geometricG (stageKnowledge (rowSpace A) stage j.val)

abbrev Bound (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (delta : ℝ) (j : Fin m)
    (V : Spaces stage := selectedV A stage) :=
  FiniteCellExecution.callBound (stageWidth stage j) (Fintype.card ι)
    (stageTau A stage j V) (Real.log (1 / delta))

structure Plan (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (delta : ℝ)
    (V : Spaces stage := selectedV A stage) where
  lesson : LinearStageLessons.Data A stage V
  execute : ∀ j label y, FiniteCellExecution (lesson.cell j label y)
    (delta / (m : ℝ)) (Bound A stage delta j V)

theorem exists_plan_for (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : Spaces stage) (hV : ∀ j, V j ≤ stageKnowledge (rowSpace A) stage j.val)
    (hR : 16 ≤ Fintype.card ι) (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta : ℝ} (hd : 0 < delta)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Nonempty (Plan A stage delta V) := by
  obtain ⟨lesson⟩ := LinearStageLessons.exists_data A stage V hV
  have he (j : Fin m) (label : Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2)
      (y : ι → ZMod 2) :
      Nonempty (FiniteCellExecution (lesson.cell j label y) (delta / (m : ℝ)) (Bound A stage delta j V)) := by
    by_cases hD : (lesson.cell j label y).Nonempty
    · exact FiniteCellExecution.exists_of_uniform_tau _ hD
        (fun i => p i.val) (fun i => hp i.val) hR hm hmR
        (Fintype.card_subtype_le _) hd hL (fun z hz => (lesson.cell_tau j label y hz).le)
    · exact ⟨{ Sample := ULift.{u} Unit
               sampleFintype := inferInstance
               law := fun _ _ => 1
               output := fun _ => 0
               calls := fun _ => 0
               cap := 0
               law_nonneg := fun _ _ => by norm_num
               law_sum := fun _ => by simp
               calls_cap := fun _ => le_rfl
               risk := fun x hx => False.elim (hD ⟨x, hx⟩)
               expected_calls := fun x hx => False.elim (hD ⟨x, hx⟩) }⟩
  exact ⟨⟨lesson, fun j label y => Classical.choice (he j label y)⟩⟩

/-- The optimising choice in E.1 is one instance of the general construction. -/
theorem exists_plan (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hR : 16 ≤ Fintype.card ι) (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta : ℝ} (hd : 0 < delta)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Nonempty (Plan A stage delta) := by
  exact exists_plan_for A stage (selectedV A stage) (fun _ => (optimalSubspace_spec _).1)
    hR hm hmR p hp hd hL

namespace Plan
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {delta : ℝ} {V : Spaces stage}

abbrev Labels (_P : Plan A stage delta V) := ∀ j, Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2

/-- The encoder is literally a function of the expert record, before any
observations or submitted answers are available. -/
def encode (P : Plan A stage delta V) (record : ρ → ZMod 2) : P.Labels :=
  fun j k => P.lesson.recordMap record ⟨j, k⟩

abbrev Sample (P : Plan A stage delta V) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2) :=
  (P.execute j (labels j) y).Sample

instance sampleFintype (P : Plan A stage delta V) (labels : P.Labels) (j : Fin m)
    (y : ι → ZMod 2) : Fintype (P.Sample labels j y) :=
  (P.execute j (labels j) y).sampleFintype

def step (P : Plan A stage delta V) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2)
    (s : P.Sample labels j y) : ι → ZMod 2 :=
  update stage j y ((P.execute j (labels j) y).output s)

def calls (P : Plan A stage delta V) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2)
    (s : P.Sample labels j y) : ℕ := (P.execute j (labels j) y).calls s

def law (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) (s : P.Sample labels j y) : ℝ :=
  (P.execute j (labels j) y).law (currentRestriction stage j.val x) s

abbrev Tape (P : Plan A stage delta V) (labels : P.Labels) :=
  ∀ j, FiniteAdaptiveChain.Table (P.Sample labels) j

abbrev tapeLaw (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) := FiniteAdaptiveChain.tableWeight (P.law labels x j)

def run (P : Plan A stage delta V) (labels : P.Labels) (w : P.Tape labels) : ℕ → (ι → ZMod 2) :=
  FiniteAdaptiveChain.run (P.step labels) 0 w

def failure (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) : Prop :=
  FiniteAdaptiveChain.actualFailure (P.step labels) 0 (knownPrefix stage x) w

def paidCalls (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) : ℕ :=
  FiniteAdaptiveChain.actualCalls (P.step labels) (P.calls labels) 0 (knownPrefix stage x) w

theorem law_nonneg (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) (s : P.Sample labels j y) : 0 ≤ P.law labels x j y s :=
  (P.execute j (labels j) y).law_nonneg _ _

theorem law_sum (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) : ∑ s, P.law labels x j y s = 1 :=
  (P.execute j (labels j) y).law_sum _

theorem tapeLaw_nonneg (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (w : FiniteAdaptiveChain.Table (P.Sample labels) j) :
    0 ≤ P.tapeLaw labels x j w :=
  FiniteAdaptiveChain.tableWeight_nonneg (P.law_nonneg labels x j) w

theorem tapeLaw_sum (P : Plan A stage delta V) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) : ∑ w, P.tapeLaw labels x j w = 1 :=
  FiniteAdaptiveChain.tableWeight_sum (β := P.Sample labels) (j := j) (P.law_sum labels x j)

theorem correct_cell_contains (P : Plan A stage delta V) (x : ι → ZMod 2) (j : Fin m) :
    currentRestriction stage j.val x ∈
      P.lesson.cell j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val) := by
  unfold encode
  rw [P.lesson.record_factorization]
  exact P.lesson.correct_prefix_contains j x _ (prefix_correct stage x j.val)
theorem risk (P : Plan A stage delta V) (hm : 1 ≤ m) (x : ι → ZMod 2) :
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

theorem expected_calls (P : Plan A stage delta V) (x : ι → ZMod 2) :
    FiniteStageChain.expect (P.tapeLaw (P.encode (A.mulVec x)) x)
      (fun w => (P.paidCalls (P.encode (A.mulVec x)) x w : ℝ)) ≤
      ∑ j, Bound A stage delta j V := by
  apply FiniteAdaptiveChain.actual_expected_calls_le_sum (β := P.Sample (P.encode (A.mulVec x)))
    (P.step (P.encode (A.mulVec x))) (P.calls (P.encode (A.mulVec x))) 0
    (knownPrefix stage x) (prefix_zero stage x).symm
    (P.law (P.encode (A.mulVec x)) x) (P.law_nonneg _ x) (P.law_sum _ x)
  intro j
  exact (P.execute j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val)).expected_calls _
    (P.correct_cell_contains x j)

theorem finite_cap (P : Plan A stage delta V) (labels : P.Labels) :
    ∃ cap : ℕ, ∀ x w, P.paidCalls labels x w ≤ cap := by
  refine ⟨∑ j, ∑ y, (P.execute j (labels j) y).cap, ?_⟩
  intro x w
  apply FiniteAdaptiveChain.actual_calls_cap
  intro j y s
  exact ((P.execute j (labels j) y).calls_cap s).trans
    (Finset.single_le_sum (f := fun y => (P.execute j (labels j) y).cap)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))

end Plan
end
end LinearStageExecution
end PaperMath
