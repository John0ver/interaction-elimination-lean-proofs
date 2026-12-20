module

public import PaperMath.Common.FiniteStageChain

/-! An actual finite adaptive execution. Each stage has independent fresh tapes
for every possible public state. The executed rule reads the tape indexed by its
own previously computed state. Truth enters only the law and external stopping
feedback. The correct-history coupling is proved pathwise. -/
@[expose] public section
namespace PaperMath
namespace FiniteAdaptiveChain
noncomputable section
open scoped Classical

variable {S : Type*} [Fintype S] {m : ℕ}
variable {β : Fin m → S → Type*} [∀ j s, Fintype (β j s)]

abbrev Table (β : Fin m → S → Type*) (j : Fin m) := ∀ s, β j s

def tableWeight (p : ∀ s, β j s → ℝ) (w : Table β j) : ℝ := ∏ s, p s (w s)

omit [∀ j s, Fintype (β j s)] in
theorem tableWeight_nonneg {p : ∀ s, β j s → ℝ} (hp : ∀ s t, 0 ≤ p s t)
    (w : Table β j) : 0 ≤ tableWeight p w :=
  Finset.prod_nonneg (fun s _ => hp s (w s))

theorem tableWeight_sum {p : ∀ s, β j s → ℝ} (hs : ∀ s, ∑ t, p s t = 1) :
    ∑ w, tableWeight p w = 1 := by
  unfold tableWeight
  rw [← Fintype.prod_sum]
  simp [hs]

/-- Exact marginal of the tape selected by a fixed history. -/
theorem tableWeight_marginal (p : ∀ s, β j s → ℝ) (hs : ∀ s, ∑ t, p s t = 1)
    (s₀ : S) (f : β j s₀ → ℝ) :
    (∑ w, tableWeight p w * f (w s₀)) = ∑ t, p s₀ t * f t := by
  let g : ∀ s, β j s → ℝ := fun s t => p s t * if h : s = s₀ then f (h ▸ t) else 1
  have hpoint (w : Table β j) : tableWeight p w * f (w s₀) = ∏ s, g s (w s) := by
    dsimp [g]
    rw [Finset.prod_mul_distrib]
    simp [tableWeight]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hsum (s : S) : (∑ t, g s t) = if s = s₀ then (∑ t, p s₀ t * f t) else 1 := by
    by_cases h : s = s₀
    · subst s; simp [g]
    · simp [g, h, hs]
  simp_rw [hsum]
  simp

/-- The submission rule is computed recursively from its own earlier state. -/
def run (step : ∀ j s, β j s → S) (initial : S) (w : ∀ j, Table β j) : ℕ → S
  | 0 => initial
  | n + 1 => if h : n < m then
      step ⟨n, h⟩ (run step initial w n) (w ⟨n, h⟩ (run step initial w n))
    else run step initial w n

def good (step : ∀ j s, β j s → S) (correct : ℕ → S) (j : Fin m) (w : Table β j) : Bool :=
  decide (step j (correct j.val) (w (correct j.val)) = correct (j.val + 1))

def actualReached (step : ∀ j s, β j s → S) (initial : S) (correct : ℕ → S)
    (w : ∀ j, Table β j) (n : ℕ) : Prop :=
  ∀ i : Fin m, i.val < n → run step initial w (i.val + 1) = correct (i.val + 1)

def actualFailure (step : ∀ j s, β j s → S) (initial : S) (correct : ℕ → S)
    (w : ∀ j, Table β j) : Prop :=
  ∃ i : Fin m, run step initial w (i.val + 1) ≠ correct (i.val + 1)

/-- The external environment stops after its first incorrect submission. -/
def actualCalls (step : ∀ j s, β j s → S) (calls : ∀ j s, β j s → ℕ)
    (initial : S) (correct : ℕ → S) (w : ∀ j, Table β j) : ℕ :=
  ∑ j, if actualReached step initial correct w j.val then
    calls j (run step initial w j.val) (w j (run step initial w j.val)) else 0

omit [Fintype S] [∀ j s, Fintype (β j s)] in
theorem run_eq_correct_of_good (step : ∀ j s, β j s → S) (initial : S)
    (correct : ℕ → S) (hzero : initial = correct 0) (w : ∀ j, Table β j)
    {n : ℕ} (hn : n ≤ m)
    (hgood : ∀ i : Fin m, i.val < n → good step correct i (w i) = true) :
    run step initial w n = correct n := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
    have hnm : n < m := by omega
    have hprev := ih (by omega) (fun i hi => hgood i (by omega))
    have hnext := hgood ⟨n, hnm⟩ (by simp)
    simp only [good, decide_eq_true_eq] at hnext
    rw [run, dite_eq_left hnm, hprev]
    exact hnext

omit [Fintype S] [∀ j s, Fintype (β j s)] in
theorem run_eq_correct_of_actualReached (step : ∀ j s, β j s → S) (initial : S)
    (correct : ℕ → S) (hzero : initial = correct 0) (w : ∀ j, Table β j)
    {n : ℕ} (hn : n ≤ m) (hreach : actualReached step initial correct w n) :
    run step initial w n = correct n := by
  cases n with
  | zero => exact hzero
  | succ n => exact hreach ⟨n, by omega⟩ (by simp)

omit [Fintype S] [∀ j s, Fintype (β j s)] in
theorem actualReached_iff (step : ∀ j s, β j s → S) (initial : S)
    (correct : ℕ → S) (hzero : initial = correct 0) (w : ∀ j, Table β j)
    (n : ℕ) (_hn : n ≤ m) :
    actualReached step initial correct w n ↔
      ∀ i : Fin m, i.val < n → good step correct i (w i) = true := by
  constructor
  · intro ha i hi
    have hp : actualReached step initial correct w i.val := fun k hk => ha k (by omega)
    have he := run_eq_correct_of_actualReached step initial correct hzero w (by omega) hp
    have hnext := ha i hi
    simp only [good, decide_eq_true_eq]
    rw [run, dite_eq_left i.isLt] at hnext
    exact (congrArg (fun s => step i s (w i s)) he).symm.trans hnext
  · intro hg i hi
    exact run_eq_correct_of_good step initial correct hzero w (by omega)
      (fun k hk => hg k (by omega))

omit [Fintype S] [∀ j s, Fintype (β j s)] in
theorem actualFailure_iff (step : ∀ j s, β j s → S) (initial : S)
    (correct : ℕ → S) (hzero : initial = correct 0) (w : ∀ j, Table β j) :
    actualFailure step initial correct w ↔ FiniteStageChain.failed (good step correct) w := by
  have h := actualReached_iff step initial correct hzero w m le_rfl
  simpa only [actualReached, actualFailure, FiniteStageChain.failed, Fin.is_lt, forall_const,
    not_forall, Bool.not_eq_true] using not_congr h

omit [Fintype S] [∀ j s, Fintype (β j s)] in
theorem actualCalls_eq (step : ∀ j s, β j s → S) (calls : ∀ j s, β j s → ℕ)
    (initial : S) (correct : ℕ → S) (hzero : initial = correct 0) (w : ∀ j, Table β j) :
    actualCalls step calls initial correct w =
      FiniteStageChain.stoppedCalls (good step correct)
        (fun j t => calls j (correct j.val) (t (correct j.val))) w := by
  apply Finset.sum_congr rfl
  intro j _
  have hequiv := actualReached_iff step initial correct hzero w j.val (Nat.le_of_lt j.isLt)
  have hequiv' : actualReached step initial correct w j.val ↔
      FiniteStageChain.reached (good step correct) w j := hequiv
  rw [hequiv']
  split_ifs with h
  · have he := run_eq_correct_of_good step initial correct hzero w (Nat.le_of_lt j.isLt) h
    exact congrArg (fun s => calls j s (w j s)) he
  · rfl

/-- Risk of the actual adaptive execution, with all its fresh-history tapes. -/
theorem actual_risk_le_sum (step : ∀ j s, β j s → S) (initial : S)
    (correct : ℕ → S) (hzero : initial = correct 0)
    (p : ∀ j s, β j s → ℝ) (hp : ∀ j s t, 0 ≤ p j s t)
    (hs : ∀ j s, ∑ t, p j s t = 1) (eps : Fin m → ℝ)
    (hrisk : ∀ j, (∑ t, p j (correct j.val) t *
      if step j (correct j.val) t = correct (j.val + 1) then 0 else 1) ≤ eps j) :
    FiniteStageChain.expect (fun j => tableWeight (p j))
      (fun w => if actualFailure step initial correct w then 1 else 0) ≤ ∑ j, eps j := by
  simp_rw [actualFailure_iff step initial correct hzero]
  apply FiniteStageChain.chain_risk_le_sum _
    (fun j t => tableWeight_nonneg (hp j) t) (fun j => tableWeight_sum (hs j))
  intro j
  have hm := tableWeight_marginal (p j) (hs j) (correct j.val)
    (fun t => if step j (correct j.val) t = correct (j.val + 1) then (0 : ℝ) else 1)
  simpa [good] using hm.trans_le (hrisk j)

/-- Every call in the first failing stage is included in this expectation. -/
theorem actual_expected_calls_le_sum (step : ∀ j s, β j s → S)
    (calls : ∀ j s, β j s → ℕ) (initial : S) (correct : ℕ → S)
    (hzero : initial = correct 0) (p : ∀ j s, β j s → ℝ)
    (hp : ∀ j s t, 0 ≤ p j s t) (hs : ∀ j s, ∑ t, p j s t = 1)
    (C : Fin m → ℝ)
    (hcost : ∀ j, (∑ t, p j (correct j.val) t * (calls j (correct j.val) t : ℝ)) ≤ C j) :
    FiniteStageChain.expect (fun j => tableWeight (p j))
      (fun w => (actualCalls step calls initial correct w : ℝ)) ≤ ∑ j, C j := by
  simp_rw [actualCalls_eq step calls initial correct hzero]
  apply FiniteStageChain.chain_expected_calls_le_sum _
    (fun j t => tableWeight_nonneg (hp j) t) (fun j => tableWeight_sum (hs j))
  intro j
  exact (tableWeight_marginal (p j) (hs j) (correct j.val)
    (fun t => (calls j (correct j.val) t : ℝ))).trans_le (hcost j)

omit [Fintype S] [∀ j s, Fintype (β j s)] in
theorem actual_calls_cap (step : ∀ j s, β j s → S) (calls : ∀ j s, β j s → ℕ)
    (initial : S) (correct : ℕ → S) (cap : Fin m → ℕ)
    (hcap : ∀ j s t, calls j s t ≤ cap j) (w : ∀ j, Table β j) :
    actualCalls step calls initial correct w ≤ ∑ j, cap j := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact hcap _ _ _
  · exact Nat.zero_le _

end
end FiniteAdaptiveChain
end PaperMath
