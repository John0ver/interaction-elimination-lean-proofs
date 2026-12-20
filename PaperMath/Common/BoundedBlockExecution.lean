module

public import PaperMath.Common.BoundedBlockNumerics
public import PaperMath.Common.WordObservationLaw
public import PaperMath.Common.FiniteStageChain
public import PaperMath.Appendix.ARankSums

@[expose] public section
namespace PaperMath
namespace BoundedBlock
noncomputable section
open scoped Classical
open BSC
variable {ι : Type*} [Fintype ι] {m : ℕ}

abbrev Block (stage : ι → Fin m) (j : Fin m) := {i // (stage i).val = j.val}
local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (Block stage j) := Classical.decEq _
abbrev Tape (stage : ι → Fin m) (n : ℕ) := ∀ j, Block stage j → Fin n → Bool
abbrev Record (stage : ι → Fin m) (n : ℕ) := Tape stage n × (Fin m → Bool)

/-- Each block submits only the majority of its own observations. -/
def blockOutput (stage : ι → Fin m) (n : ℕ) (j : Fin m)
    (s : Block stage j → Fin n → Bool) : Block stage j → ZMod 2 := binaryMajorityWord s

def blockLaw (stage : ι → Fin m) (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ)
    (j : Fin m) : (Block stage j → Fin n → Bool) → ℝ :=
  wordObservationLaw (fun i => p i.val) (currentRestriction stage j.val x) n

/-- This is the external complete-submission feedback, not an input to a block's rule. -/
def feedback (stage : ι → Fin m) (x : ι → ZMod 2) (n : ℕ) (j : Fin m)
    (s : Block stage j → Fin n → Bool) : Bool :=
  decide (blockOutput stage n j s = currentRestriction stage j.val x)

def feedbackArray (stage : ι → Fin m) (x : ι → ZMod 2) (n : ℕ)
    (s : Tape stage n) : Fin m → Bool := fun j => feedback stage x n j (s j)

def before (b : Fin m → Bool) (j : Fin m) : Prop := ∀ k, k < j → b k = true

/-- No later block is submitted after a failed external feedback bit. -/
def submitted (stage : ι → Fin m) (n : ℕ) (u : Record stage n) (j : Fin m) :
    Option (Block stage j → ZMod 2) :=
  if before u.2 j then some (blockOutput stage n j (u.1 j)) else none

/-- Padded whole-word output: padding is fixed zero and is never a submission. -/
def output (stage : ι → Fin m) (n : ℕ) (u : Record stage n) : ι → ZMod 2 :=
  fun i => match submitted stage n u (stage i) with
    | some z => z ⟨i, rfl⟩
    | none => 0

/-- Actual calls, including the first failed stage, and no calls in later stages. -/
def calls (stage : ι → Fin m) (n : ℕ) (u : Record stage n) : ℕ :=
  ∑ j, if before u.2 j then stageWidth stage j * n else 0

/-- Full future tapes are only a coupling device. The observable rules above
inspect only reached blocks and past external feedback. -/
def law (stage : ι → Fin m) (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ)
    (u : Record stage n) : ℝ :=
  if u.2 = feedbackArray stage x n u.1 then
    FiniteStageChain.weight (blockLaw stage p x n) u.1 else 0

omit [Fintype ι] in
theorem submitted_none_after_failure (stage : ι → Fin m) (n : ℕ)
    (u : Record stage n) {j k : Fin m} (hjk : j < k) (hj : u.2 j = false) :
    submitted stage n u k = none := by
  have hb : ¬ before u.2 k := by
    intro h
    have := h j hjk
    simp [hj] at this
  simp [submitted, hb]

omit [Fintype ι] in
/-- The current submission sees only previous external feedback and, if
reached, the current observations; later and unreached tapes cannot affect it. -/
theorem submitted_eq_of_observed_prefix (stage : ι → Fin m) (n : ℕ)
    (u v : Record stage n) (j : Fin m)
    (hpast : ∀ k, k < j → u.2 k = v.2 k)
    (hobs : before u.2 j → u.1 j = v.1 j) :
    submitted stage n u j = submitted stage n v j := by
  have hb : before u.2 j ↔ before v.2 j := by
    constructor
    · intro h k hk
      rw [← hpast k hk]
      exact h k hk
    · intro h k hk
      rw [hpast k hk]
      exact h k hk
  by_cases hu : before u.2 j
  · have hv := hb.mp hu
    simp only [submitted, hu, hv, ite_true, hobs hu]
  · have hv : ¬ before v.2 j := fun h => hu (hb.mpr h)
    simp only [submitted, hu, hv, ite_false]

theorem calls_eq_stoppedCalls (stage : ι → Fin m) (x : ι → ZMod 2) (n : ℕ)
    (s : Tape stage n) : calls stage n (s, feedbackArray stage x n s) =
      FiniteStageChain.stoppedCalls (feedback stage x n)
        (fun j _ => stageWidth stage j * n) s := rfl

theorem calls_le_cap (stage : ι → Fin m) (n : ℕ) (u : Record stage n) :
    calls stage n u ≤ Fintype.card ι * n := by
  calc
    _ ≤ ∑ j, stageWidth stage j * n := Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
    _ = _ := by rw [← Finset.sum_mul, stageWidth_sum]

theorem blockLaw_nonneg (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → ZMod 2) (n : ℕ)
    (j : Fin m) (s : Block stage j → Fin n → Bool) : 0 ≤ blockLaw stage p x n j s :=
  wordObservationLaw_nonneg (fun i : Block stage j => p i.val)
    (fun i => hp i.val) (fun i => hp' i.val) (currentRestriction stage j.val x) n s

theorem blockLaw_sum (stage : ι → Fin m) (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ)
    (j : Fin m) : ∑ s, blockLaw stage p x n j s = 1 :=
  wordObservationLaw_sum (fun i : Block stage j => p i.val) (currentRestriction stage j.val x) n

theorem law_nonneg (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → ZMod 2) (n : ℕ)
    (u : Record stage n) : 0 ≤ law stage p x n u := by
  unfold law
  split_ifs
  · exact FiniteStageChain.weight_nonneg (blockLaw_nonneg stage p hp hp' x n) u.1
  · exact le_refl _

/-- Deterministic external feedback is added without changing the observation law. -/
theorem law_expect (stage : ι → Fin m) (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ)
    (f : Record stage n → ℝ) :
    (∑ u, law stage p x n u * f u) =
      FiniteStageChain.expect (blockLaw stage p x n)
        (fun s => f (s, feedbackArray stage x n s)) := by
  rw [Fintype.sum_prod_type]
  unfold FiniteStageChain.expect
  apply Finset.sum_congr rfl
  intro s _
  simp [law]

theorem law_sum (stage : ι → Fin m) (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) :
    ∑ u, law stage p x n u = 1 := by
  have h := law_expect stage p x n (fun _ => 1)
  simpa only [mul_one, FiniteStageChain.expect,
    FiniteStageChain.weight_sum (blockLaw_sum stage p x n)] using h

theorem output_eq_of_no_failure (stage : ι → Fin m) (x : ι → ZMod 2) (n : ℕ)
    (s : Tape stage n) (hf : ¬ FiniteStageChain.failed (feedback stage x n) s) :
    output stage n (s, feedbackArray stage x n s) = x := by
  have hg (j : Fin m) : feedback stage x n j (s j) = true := by
    exact Bool.eq_true_of_not_eq_false (fun h => hf ⟨j, h⟩)
  have ho (j : Fin m) : blockOutput stage n j (s j) = currentRestriction stage j.val x :=
    of_decide_eq_true (hg j)
  funext i
  have hb : before (feedbackArray stage x n s) (stage i) := fun j _ => hg j
  simp only [output, submitted, hb, ite_true]
  exact congrFun (ho (stage i)) ⟨i, rfl⟩

theorem chain_error_le (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) (hn : 0 < n) :
    FiniteStageChain.expect (blockLaw stage p x n)
      (fun s => if FiniteStageChain.failed (feedback stage x n) s then 1 else 0) ≤
        (Fintype.card ι : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  have hb (j : Fin m) :
      (∑ s, blockLaw stage p x n j s * if feedback stage x n j s = false then 1 else 0) ≤
        (stageWidth stage j : ℝ) * Real.exp (-(n : ℝ) / 32) := by
    have h := wordObservationLaw_error (fun i : Block stage j => p i.val)
      (fun i => hp i.val) (fun i => hp' i.val) n hn (currentRestriction stage j.val x)
    convert h using 1
    · apply Finset.sum_congr rfl
      intro s _
      congr 1
      by_cases he : binaryMajorityWord s = currentRestriction stage j.val x
      · simp [feedback, blockOutput, he]
      · simp [feedback, blockOutput, he]
    · rfl
  have h := FiniteStageChain.chain_risk_le_sum (blockLaw stage p x n)
    (blockLaw_nonneg stage p hp (fun i => by linarith [hp' i]) x n)
    (blockLaw_sum stage p x n) (feedback stage x n)
    (fun j => (stageWidth stage j : ℝ) * Real.exp (-(n : ℝ) / 32)) hb
  simpa only [← Finset.sum_mul, ← Nat.cast_sum, stageWidth_sum] using h

theorem output_error_le (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n : ℕ) (hn : 0 < n) :
    (∑ u, law stage p x n u * if output stage n u = x then 0 else 1) ≤
      (Fintype.card ι : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  rw [law_expect]
  apply le_trans ?_ (chain_error_le stage p hp hp' x n hn)
  apply FiniteStageChain.expect_mono
    (blockLaw_nonneg stage p hp (fun i => by linarith [hp' i]) x n)
  intro s
  by_cases hf : FiniteStageChain.failed (feedback stage x n) s
  · simp only [hf, ite_true]
    split_ifs <;> norm_num
  · simp only [hf, ite_false, output_eq_of_no_failure stage x n s hf, ite_true]
    exact le_refl _

end
end BoundedBlock
end PaperMath
