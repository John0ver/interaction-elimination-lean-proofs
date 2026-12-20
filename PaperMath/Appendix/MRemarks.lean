module

public import PaperMath.Common.WordObservationLaw
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! The explicit mathematical counterexamples of Remarks M.2 and M.3,
final PDF physical page 91. No external comparison theorem is asserted. -/
@[expose] public section
namespace PaperMath
namespace MExamples
noncomputable section
open scoped Classical ENNReal
open MeasureTheory InformationTheory

local instance : MeasurableSpace Bool := ⊤

abbrev TwoBits := Bool × Bool
def firstMessage (x : TwoBits) : Bool := xor x.1 x.2
def messageLaw (x : TwoBits) : Measure Bool := Measure.dirac (firstMessage x)

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0
def bitWord (x : TwoBits) : Fin 2 → ZMod 2 := ![bitValue x.1, bitValue x.2]

/-- The advice is the value of the actual row A=(1,1). -/
theorem linear_parity_record (x : TwoBits) :
    dotProduct (![1,1] : Fin 2 → ZMod 2) (bitWord x) = bitValue (firstMessage x) := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem first_message_laws : messageLaw (false, false) = Measure.dirac false ∧
    messageLaw (false, true) = Measure.dirac true := by exact ⟨rfl, rfl⟩

theorem first_message_not_absolutelyContinuous :
    ¬ messageLaw (false, false) ≪ messageLaw (false, true) := by
  intro h
  have hz : messageLaw (false, true) ({false} : Set Bool) = 0 := by
    simp [messageLaw, firstMessage]
  have hzero := h hz
  simp [messageLaw, firstMessage] at hzero

/-- The full paid-message prefix already has infinite relative entropy,
before taking any noisy coordinate observation. -/
theorem remark_M2_message_divergence :
    klDiv (messageLaw (false, false)) (messageLaw (false, true)) = ∞ :=
  klDiv_of_not_ac first_message_not_absolutelyContinuous

/-- The message prefix is compatible with a reliable finite full reconstruction:
the continuation is the actual observation-only majority rule. -/
theorem remark_M2_reliable_continuation {ι : Type*} [Fintype ι]
    (hr : 1 ≤ Fintype.card ι) (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (delta : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1) :
    ∃ samples : ℕ, ∀ x : ι → ZMod 2,
      (∀ responses : ι → Fin samples → Bool, 0 ≤ BSC.wordObservationLaw p x samples responses) ∧
      (∑ responses : ι → Fin samples → Bool, BSC.wordObservationLaw p x samples responses = 1) ∧
      (∑ responses : ι → Fin samples → Bool, BSC.wordObservationLaw p x samples responses *
        if BSC.binaryMajorityWord responses ≠ x then 1 else 0) ≤ delta := by
  refine ⟨C2.majoritySamples (4 * (Fintype.card ι : ℝ) / delta), ?_⟩
  intro x
  have h := BSC.wordObservationLaw_fallback_error p (fun i => by linarith [(hp i).1])
    (fun i => (hp i).2) hr delta hd hd1 x
  refine ⟨BSC.wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
    (fun i => by linarith [(hp i).2]) x _, BSC.wordObservationLaw_sum p x _, ?_⟩
  exact h.trans (by linarith : delta / 4 ≤ delta)

def prior (_ : TwoBits) : ℝ := 1 / 4
def posterior (x : TwoBits) : ℝ := if firstMessage x = false then 1 / 2 else 0
def leftMarginal (q : TwoBits → ℝ) (a : Bool) : ℝ := ∑ b : Bool, q (a, b)
def rightMarginal (q : TwoBits → ℝ) (b : Bool) : ℝ := ∑ a : Bool, q (a, b)

theorem prior_uniform_independent :
    (∑ x : TwoBits, prior x = 1) ∧
    (∀ a, leftMarginal prior a = 1 / 2) ∧
    (∀ b, rightMarginal prior b = 1 / 2) ∧
    (∀ a b, prior (a,b) = leftMarginal prior a * rightMarginal prior b) := by
  norm_num [prior, leftMarginal, rightMarginal, Fintype.sum_prod_type, Fintype.sum_bool]

theorem parity_event_mass :
    (∑ x : TwoBits, prior x * if firstMessage x = false then 1 else 0) = 1 / 2 := by
  norm_num [prior, firstMessage, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Actual Bayes conditioning on the expert's parity-zero advice. -/
theorem posterior_is_conditional : ∀ x : TwoBits,
    posterior x =
      (prior x * if firstMessage x = false then 1 else 0) /
        (∑ y : TwoBits, prior y * if firstMessage y = false then 1 else 0) := by
  intro x
  rw [parity_event_mass]
  simp only [posterior, prior]
  split_ifs <;> norm_num

theorem posterior_uniform_diagonal :
    (∑ x : TwoBits, posterior x = 1) ∧
    posterior (false,false) = 1 / 2 ∧ posterior (true,true) = 1 / 2 ∧
    posterior (false,true) = 0 ∧ posterior (true,false) = 0 ∧
    (∀ a, leftMarginal posterior a = 1 / 2) ∧
    (∀ b, rightMarginal posterior b = 1 / 2) := by
  norm_num [posterior, firstMessage, leftMarginal, rightMarginal,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- The posterior is not the product of its marginals. -/
theorem remark_M3_conditioning_couples :
    ¬ ∀ a b, posterior (a,b) = leftMarginal posterior a * rightMarginal posterior b := by
  intro h
  have hh := h false false
  norm_num [posterior, firstMessage, leftMarginal, rightMarginal, Fintype.sum_bool] at hh

variable {κ : Type*} [Fintype κ]
def extendedPrior (q : κ → ℝ) (x : TwoBits × κ) : ℝ := prior x.1 * q x.2
def extendedPosterior (q : κ → ℝ) (x : TwoBits × κ) : ℝ := posterior x.1 * q x.2

theorem extended_prior_is_probability (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hs : ∑ k, q k = 1) :
    (∀ x, 0 ≤ extendedPrior q x) ∧ (∑ x, extendedPrior q x = 1) := by
  constructor
  · intro x
    exact mul_nonneg (by norm_num [prior]) (hq x.2)
  · simp only [extendedPrior, Fintype.sum_prod_type, ← Finset.mul_sum, hs, mul_one]
    simpa only [Fintype.sum_prod_type] using prior_uniform_independent.1

theorem extended_posterior_is_probability (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hs : ∑ k, q k = 1) :
    (∀ x, 0 ≤ extendedPosterior q x) ∧ (∑ x, extendedPosterior q x = 1) := by
  constructor
  · intro x
    apply mul_nonneg _ (hq x.2)
    unfold posterior
    split_ifs <;> norm_num
  · simp only [extendedPosterior, Fintype.sum_prod_type, ← Finset.mul_sum, hs, mul_one]
    simpa only [Fintype.sum_prod_type] using posterior_uniform_diagonal.1

/-- Independent additional coordinates preserve exactly the two-bit posterior,
so increasing the ambient dimension does not remove the dependence. -/
theorem extended_posterior_marginal (q : κ → ℝ) (hs : ∑ k, q k = 1) (x : TwoBits) :
    (∑ k, extendedPosterior q (x,k)) = posterior x := by
  simp only [extendedPosterior, ← Finset.mul_sum, hs, mul_one]

theorem extended_posterior_is_conditional (q : κ → ℝ) (hs : ∑ k, q k = 1) :
    ∀ x : TwoBits × κ, extendedPosterior q x =
      (extendedPrior q x * if firstMessage x.1 = false then 1 else 0) /
        (∑ y : TwoBits × κ, extendedPrior q y * if firstMessage y.1 = false then 1 else 0) := by
  have hevent : (∑ y : TwoBits × κ,
      extendedPrior q y * if firstMessage y.1 = false then (1 : ℝ) else 0) = 1 / 2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x : TwoBits, prior x * if firstMessage x = false then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : firstMessage x = false
        · simp [extendedPrior, h, ← Finset.mul_sum, hs]
        · simp [h]
      _ = _ := parity_event_mass
  intro x
  rw [hevent]
  have hx := posterior_is_conditional x.1
  rw [parity_event_mass] at hx
  unfold extendedPosterior extendedPrior
  rw [hx]
  ring

end
end MExamples
end PaperMath
