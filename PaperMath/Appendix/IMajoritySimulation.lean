module

public import PaperMath.Common.BitObservationLaw
public import PaperMath.Common.C2Numerics
public import PaperMath.Common.FiniteAdaptiveChain

/-! The mathematical repeated-observation simulation in Appendix I.3,
final PDF physical page 66: pointwise error and actual BSC call counts only. -/
@[expose] public section
namespace PaperMath
namespace MajoritySimulation
noncomputable section
open scoped Classical
open BSC
variable {ι S : Type*} [Fintype S] {q : ℕ}

def exactRun (query : Fin q → S → ι) (next : Fin q → S → Bool → S)
    (initial : S) (x : ι → Bool) : ℕ → S
  | 0 => initial
  | n + 1 => if h : n < q then
      next ⟨n,h⟩ (exactRun query next initial x n) (x (query ⟨n,h⟩ (exactRun query next initial x n)))
    else exactRun query next initial x n

def step (next : Fin q → S → Bool → S) (n : ℕ) : Fin q → S → (Fin n → Bool) → S :=
  fun j s responses => next j s (majorityBit responses)

def law (query : Fin q → S → ι) (p : ι → ℝ) (x : ι → Bool) (n : ℕ) :
    Fin q → S → (Fin n → Bool) → ℝ :=
  fun j s => bitObservationLaw (p (query j s)) (x (query j s)) n

abbrev Tape (S : Type*) (q n : ℕ) := Fin q → S → Fin n → Bool

def tapeLaw (query : Fin q → S → ι) (p : ι → ℝ) (x : ι → Bool) (n : ℕ) :
    Tape S q n → ℝ :=
  FiniteStageChain.weight (fun j => FiniteAdaptiveChain.tableWeight
    (β := fun (_ : Fin q) (_ : S) => Fin n → Bool) (j := j) (law query p x n j))

/-- The simulator's output rule receives only responses and its public state. -/
def output (next : Fin q → S → Bool → S) (initial : S) (n : ℕ) (w : Tape S q n) : S :=
  FiniteAdaptiveChain.run (step next n) initial w q

def calls (q n : ℕ) (_ : Tape S q n) : ℕ := q * n

theorem tapeLaw_nonneg (query : Fin q → S → ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → Bool)
    (n : ℕ) (w : Tape S q n) : 0 ≤ tapeLaw query p x n w :=
  FiniteStageChain.weight_nonneg (fun j s => FiniteAdaptiveChain.tableWeight_nonneg
    (β := fun (_ : Fin q) (_ : S) => Fin n → Bool) (j := j)
    (fun y => bitObservationLaw_nonneg (hp _) (hp' _) (x (query j y)) n) s) w

theorem tapeLaw_sum (query : Fin q → S → ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → Bool) (n : ℕ) :
    ∑ w, tapeLaw query p x n w = 1 :=
  FiniteStageChain.weight_sum (fun j => FiniteAdaptiveChain.tableWeight_sum
    (β := fun (_ : Fin q) (_ : S) => Fin n → Bool) (j := j)
    (fun s => bitObservationLaw_sum (hp _) (hp' _) (x (query j s)) n))

/-- Every adaptive exact state is followed except on a union of actual
majority errors; the queried coordinate may depend on all earlier states. -/
theorem state_path_error (query : Fin q → S → ι) (next : Fin q → S → Bool → S)
    (initial : S) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x : ι → Bool) (n : ℕ) (hn : 0 < n) :
    (∑ w : Tape S q n, tapeLaw query p x n w *
      if FiniteAdaptiveChain.actualFailure (step next n) initial (exactRun query next initial x) w
        then 1 else 0) ≤ (q : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  have h := FiniteAdaptiveChain.actual_risk_le_sum
    (β := fun (_ : Fin q) (_ : S) => Fin n → Bool) (step next n) initial
    (exactRun query next initial x) rfl (law query p x n)
    (fun j s => bitObservationLaw_nonneg (hp _) (by linarith [hp' (query j s)]) _ n)
    (fun j s => bitObservationLaw_sum (hp _) (by linarith [hp' (query j s)]) _ n)
    (fun _ => Real.exp (-(n : ℝ) / 32)) ?_
  · simpa only [FiniteStageChain.expect, tapeLaw, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  · intro j
    have herr := bitObservationLaw_majority_error (hp (query j (exactRun query next initial x j.val)))
      (hp' _) (x (query j (exactRun query next initial x j.val))) n hn
    apply le_trans _ herr
    apply Finset.sum_le_sum
    intro responses _
    apply mul_le_mul_of_nonneg_left _ (bitObservationLaw_nonneg (hp _)
      (by linarith [hp' (query j (exactRun query next initial x j.val))]) _ n responses)
    have heq : exactRun query next initial x (j.val + 1) =
        next j (exactRun query next initial x j.val)
          (x (query j (exactRun query next initial x j.val))) := by
      simp only [exactRun, dite_eq_left j.isLt]
    rw [heq]
    by_cases hm : majorityBit responses = x (query j (exactRun query next initial x j.val))
    · simp only [step, hm, ite_true, ne_eq, not_true_eq_false, ite_false]
      exact le_rfl
    · rw [ite_eq_left hm]
      split_ifs <;> norm_num

theorem final_error (hq : 1 ≤ q) (query : Fin q → S → ι) (next : Fin q → S → Bool → S)
    (initial : S) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (x : ι → Bool) (n : ℕ) (hn : 0 < n) :
    (∑ w : Tape S q n, tapeLaw query p x n w *
      if output next initial n w = exactRun query next initial x q then 0 else 1) ≤
        (q : ℝ) * Real.exp (-(n : ℝ) / 32) := by
  apply le_trans _ (state_path_error query next initial p hp hp' x n hn)
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (tapeLaw_nonneg query p hp (fun i => by linarith [hp' i]) x n w)
  by_cases he : output next initial n w = exactRun query next initial x q
  · rw [ite_eq_left he]
    split_ifs <;> norm_num
  · have hf : FiniteAdaptiveChain.actualFailure (step next n) initial
        (exactRun query next initial x) w := by
      refine ⟨⟨q - 1, by omega⟩, ?_⟩
      have hlast : q - 1 + 1 = q := by omega
      simpa only [hlast, output] using he
    rw [ite_eq_right he, ite_eq_left hf]

/-- Complete probability and observation-count statement from I.3. Any
deterministic decoder of the final exact state inherits the same risk bound. -/
theorem appendix_I_majority_simulation (hq : 1 ≤ q)
    (query : Fin q → S → ι) (next : Fin q → S → Bool → S) (initial : S)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (delta : ℝ) (hd : 0 < delta) (hd' : delta ≤ 1 / 8) :
    ∃ n : ℕ,
      (q * n : ℝ) ≤ 1024 * (q : ℝ) * Real.log ((q : ℝ) / delta) ∧
      (∀ w : Tape S q n, calls q n w = q * n) ∧
      ∀ x : ι → Bool,
        (∀ w, 0 ≤ tapeLaw query p x n w) ∧
        (∑ w, tapeLaw query p x n w = 1) ∧
        (∑ w, tapeLaw query p x n w *
          if output next initial n w = exactRun query next initial x q then 0 else 1) ≤ delta := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : (2 : ℝ) ≤ (q : ℝ) / delta := (le_div_iff₀ hd).mpr (by linarith)
  let n := C2.majoritySamples ((q : ℝ) / delta)
  have hn : 0 < n := C2.majoritySamples_pos _
  have hnlog := C2.majoritySamples_le_log ha
  have he := C2.majoritySamples_error (show 1 ≤ (q : ℝ) / delta by linarith)
  have hprob : (q : ℝ) * Real.exp (-(n : ℝ) / 32) ≤ delta := by
    have h := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ q)
    have hcancel : (q : ℝ) * (1 / ((q : ℝ) / delta)) = delta := by
      field_simp
    exact h.trans_eq hcancel
  refine ⟨n, ?_, fun _ => rfl, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hnlog (by positivity : (0 : ℝ) ≤ q)
    nlinarith
  · intro x
    exact ⟨tapeLaw_nonneg query p hp (fun i => by linarith [hp' i]) x n,
      tapeLaw_sum query p hp (fun i => by linarith [hp' i]) x n,
      (final_error hq query next initial p hp hp' x n hn).trans hprob⟩

end
end MajoritySimulation
end PaperMath
