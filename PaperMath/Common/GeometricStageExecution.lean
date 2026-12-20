module

public import PaperMath.Common.StageRecordLessons
public import PaperMath.Common.FiniteCellExecution
public import PaperMath.Common.FiniteAdaptiveChain

/-! Actual D.2 execution from record-only labels and recovered prefixes.
The transition rule receives the label and previously submitted values, never
the truth; the latter parametrizes only BSC laws and external error feedback. -/
@[expose] public section
namespace PaperMath
namespace GeometricStageExecution
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}

local instance geometricStateDecidableEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

abbrev Block (stage : ι → Fin m) (j : Fin m) := {i // (stage i).val = j.val}

def knownPrefix (stage : ι → Fin m) (x : ι → ZMod 2) (n : ℕ) : ι → ZMod 2 :=
  fun i => if (stage i).val < n then x i else 0

def update (stage : ι → Fin m) (j : Fin m) (y : ι → ZMod 2)
    (z : Block stage j → ZMod 2) : ι → ZMod 2 :=
  fun i => if h : (stage i).val = j.val then z ⟨i, h⟩ else y i

omit [Fintype ι] in
theorem prefix_zero (stage : ι → Fin m) (x : ι → ZMod 2) : knownPrefix stage x 0 = 0 := by
  funext i
  simp [knownPrefix]

omit [Fintype ι] in
theorem prefix_end (stage : ι → Fin m) (x : ι → ZMod 2) : knownPrefix stage x m = x := by
  funext i
  simp [knownPrefix, (stage i).isLt]

omit [Fintype ι] in
theorem prefix_correct (stage : ι → Fin m) (x : ι → ZMod 2) (n : ℕ) :
    ∀ i, (stage i).val < n → knownPrefix stage x n i = x i := by
  intro i hi
  exact ite_eq_left hi

omit [Fintype ι] in
theorem update_prefix_iff (stage : ι → Fin m) (j : Fin m) (x : ι → ZMod 2)
    (z : Block stage j → ZMod 2) :
    update stage j (knownPrefix stage x j.val) z = knownPrefix stage x (j.val + 1) ↔
      z = currentRestriction stage j.val x := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i.val
    simpa [update, knownPrefix, i.property, currentRestriction] using hi
  · intro h
    subst z
    funext i
    by_cases he : (stage i).val = j.val
    · simp [update, knownPrefix, he, currentRestriction]
    · have hlt : (stage i).val < j.val + 1 ↔ (stage i).val < j.val := by omega
      simp [update, he, knownPrefix, hlt]

abbrev Bound (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (delta : ℝ) (j : Fin m) :=
  FiniteCellExecution.callBound (stageWidth stage j) (Fintype.card ι)
    (2 * geometricF (stageKnowledge (rowSpace A) stage j.val)) (Real.log (1 / delta))

/-- A full family of genuine cell tests, indexed by public label and prior
submission state. Empty decoded cells are unreachable from a correct knownPrefix. -/
structure Plan (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (delta : ℝ) where
  lesson : ∀ j, StageRecordLesson A stage j
  execute : ∀ j label y, FiniteCellExecution ((lesson j).decode label y)
    (delta / (m : ℝ)) (Bound A stage delta j)

theorem exists_plan (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta : ℝ} (hd : 0 < delta)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Nonempty (Plan A stage delta) := by
  let lesson := fun j => Classical.choice (exists_stageRecordLesson A stage j (hr j))
  have he (j : Fin m) (label : Fin (lesson j).bits → ZMod 2) (y : ι → ZMod 2) :
      Nonempty (FiniteCellExecution ((lesson j).decode label y)
        (delta / (m : ℝ)) (Bound A stage delta j)) := by
    by_cases hD : ((lesson j).decode label y).Nonempty
    · exact FiniteCellExecution.exists_of_uniform_tau _ hD
        (fun i => p i.val) (fun i => hp i.val) hR hm hmR
        (Fintype.card_subtype_le _) hd hL ((lesson j).certificate_bound label y)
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

namespace Plan
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {delta : ℝ}

abbrev Labels (P : Plan A stage delta) := ∀ j, Fin (P.lesson j).bits → ZMod 2

/-- The encoder is literally a function of the expert record, before any
observations or submitted answers are available. -/
def encode (P : Plan A stage delta) (record : ρ → ZMod 2) : P.Labels :=
  fun j => (P.lesson j).encode record

abbrev Sample (P : Plan A stage delta) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2) :=
  (P.execute j (labels j) y).Sample

instance sampleFintype (P : Plan A stage delta) (labels : P.Labels) (j : Fin m)
    (y : ι → ZMod 2) : Fintype (P.Sample labels j y) :=
  (P.execute j (labels j) y).sampleFintype

def step (P : Plan A stage delta) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2)
    (s : P.Sample labels j y) : ι → ZMod 2 :=
  update stage j y ((P.execute j (labels j) y).output s)

def calls (P : Plan A stage delta) (labels : P.Labels) (j : Fin m) (y : ι → ZMod 2)
    (s : P.Sample labels j y) : ℕ := (P.execute j (labels j) y).calls s

def law (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) (s : P.Sample labels j y) : ℝ :=
  (P.execute j (labels j) y).law (currentRestriction stage j.val x) s

abbrev Tape (P : Plan A stage delta) (labels : P.Labels) :=
  ∀ j, FiniteAdaptiveChain.Table (P.Sample labels) j

abbrev tapeLaw (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) := FiniteAdaptiveChain.tableWeight (P.law labels x j)

def run (P : Plan A stage delta) (labels : P.Labels) (w : P.Tape labels) : ℕ → (ι → ZMod 2) :=
  FiniteAdaptiveChain.run (P.step labels) 0 w

def failure (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) : Prop :=
  FiniteAdaptiveChain.actualFailure (P.step labels) 0 (knownPrefix stage x) w

def paidCalls (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (w : P.Tape labels) : ℕ :=
  FiniteAdaptiveChain.actualCalls (P.step labels) (P.calls labels) 0 (knownPrefix stage x) w

theorem law_nonneg (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) (s : P.Sample labels j y) : 0 ≤ P.law labels x j y s :=
  (P.execute j (labels j) y).law_nonneg _ _

theorem law_sum (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (y : ι → ZMod 2) : ∑ s, P.law labels x j y s = 1 :=
  (P.execute j (labels j) y).law_sum _

theorem tapeLaw_nonneg (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) (w : FiniteAdaptiveChain.Table (P.Sample labels) j) :
    0 ≤ P.tapeLaw labels x j w :=
  FiniteAdaptiveChain.tableWeight_nonneg (P.law_nonneg labels x j) w

theorem tapeLaw_sum (P : Plan A stage delta) (labels : P.Labels) (x : ι → ZMod 2)
    (j : Fin m) : ∑ w, P.tapeLaw labels x j w = 1 :=
  FiniteAdaptiveChain.tableWeight_sum (β := P.Sample labels) (j := j) (P.law_sum labels x j)

theorem correct_cell_contains (P : Plan A stage delta) (x : ι → ZMod 2) (j : Fin m) :
    currentRestriction stage j.val x ∈
      (P.lesson j).decode (P.encode (A.mulVec x) j) (knownPrefix stage x j.val) :=
  (P.lesson j).contains x _ (prefix_correct stage x j.val)

theorem risk (P : Plan A stage delta) (hm : 1 ≤ m) (x : ι → ZMod 2) :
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

theorem expected_calls (P : Plan A stage delta) (x : ι → ZMod 2) :
    FiniteStageChain.expect (P.tapeLaw (P.encode (A.mulVec x)) x)
      (fun w => (P.paidCalls (P.encode (A.mulVec x)) x w : ℝ)) ≤
      ∑ j, Bound A stage delta j := by
  apply FiniteAdaptiveChain.actual_expected_calls_le_sum (β := P.Sample (P.encode (A.mulVec x)))
    (P.step (P.encode (A.mulVec x))) (P.calls (P.encode (A.mulVec x))) 0
    (knownPrefix stage x) (prefix_zero stage x).symm
    (P.law (P.encode (A.mulVec x)) x) (P.law_nonneg _ x) (P.law_sum _ x)
  intro j
  exact (P.execute j (P.encode (A.mulVec x) j) (knownPrefix stage x j.val)).expected_calls _
    (P.correct_cell_contains x j)

theorem total_bits (P : Plan A stage delta) :
    ((∑ j, (P.lesson j).bits : ℕ) : ℝ) ≤ 10 * workflowPhi A stage := by
  rw [Nat.cast_sum, workflowPhi, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => (P.lesson j).bit_bound)

theorem finite_cap (P : Plan A stage delta) (labels : P.Labels) :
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
end GeometricStageExecution
end PaperMath
