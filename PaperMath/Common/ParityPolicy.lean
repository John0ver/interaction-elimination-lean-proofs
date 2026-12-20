module

public import PaperMath.Common.ParityRules
public import PaperMath.Common.FeeWorkflow

/-! Sequential coupling, including arbitrarily long adaptive runs.
Costs are the supremum over truncations of nonnegative expected actual
charges. Divergent costs are allowed. Success is obtained at a finite
prefix. The same original private tapes and expert rules are used. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open Transcript Transcript.Protocol MeasureTheory Fees
open scoped Classical ENNReal
universe u v
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ}

structure Policy (W : Workflow ι ρ m) (s : ℕ) where
  Agent : Type u
  Expert : Type v
  [agentSpace : MeasurableSpace Agent]
  [expertSpace : MeasurableSpace Expert]
  μ : Measure Agent
  ν : Measure Expert
  probA : IsProbabilityMeasure μ
  probE : IsProbabilityMeasure ν
  rules : Rules (Tool ι s) (BlockAnswer ι) (ρ → ZMod 2) Agent Expert
  measurable : rules.MeasurablePolicy
  localTools : Local rules W.stage

attribute [instance] Policy.agentSpace Policy.expertSpace Policy.probA Policy.probE

namespace Policy
variable {W : Workflow ι ρ m} (P : Policy W s)

abbrev Tape := P.Agent × P.Expert
abbrev tree (x : ι → ZMod 2) (u : Bool) (n : ℕ) (z : P.Tape) :=
  P.rules.actual z.1 (W.M.mulVec x) z.2 (blockAnswer W.stage u x) (m-1) n [] []

abbrev bits (x : ι → ZMod 2) (u : Bool) (n : ℕ) (z : P.Tape) :=
  paid P.rules z.1 (W.M.mulVec x) z.2 (blockAnswer W.stage u x) (m-1) n [] []

def success (x : ι → ZMod 2) (u : Bool) (n : ℕ) (z : P.Tape)
    (r : (P.tree x u n z).Record) : ℝ :=
  if (P.tree x u n z).answer r = some (.chosen (blockAnswer W.stage u x (m-1))) then 1 else 0

def eval (sim : Bool) (x : ι → ZMod 2) (u : Bool) (n : ℕ) (z : P.Tape)
    (f : (P.tree x u n z).Record → ℝ) : ℝ :=
  if sim then primitive W.p x (P.tree x u n z) f else enlarged x (P.tree x u n z) f

def total (sim : Bool) (x : ι → ZMod 2) (u : Bool)
    (f : ∀ n z, (P.tree x u n z).Record → ℝ) : ℝ≥0∞ :=
  ⨆ n, ∫⁻ z, ENNReal.ofReal (P.eval sim x u n z (f n z)) ∂P.μ.prod P.ν

def reliable (sim : Bool) : Prop :=
  ∀ x u, ENNReal.ofReal (1-W.δ) ≤ P.total sim x u (P.success x u)

def bill (sim : Bool) (x : ι → ZMod 2) (u : Bool) : ℝ≥0∞ :=
  P.total sim x u fun n z r =>
    W.γ * P.bits x u n z r + W.w *
      (if sim then count (P.tree x u n z) r else (P.tree x u n z).calls r : ℕ)

def profile (sim : Bool) : Profile ι := fun x u => (P.bill sim x u).toReal
def finite (sim : Bool) := ∀ x u, P.bill sim x u ≠ ∞

theorem unchanged (hs : 1 ≤ s) (x : ι → ZMod 2) (u : Bool)
    (f : ∀ n z, (P.tree x u n z).Record → ℝ) :
    P.total true x u f = P.total false x u f := by
  simp only [total,eval,↓reduceIte,Bool.false_eq_true,adaptive hs W.noise]

theorem preserves (hs : 1 ≤ s) :
    (P.reliable true ↔ P.reliable false) ∧
    ∀ x u, P.total true x u (fun n z r => P.bits x u n z r) =
      P.total false x u (fun n z r => P.bits x u n z r) := by
  refine ⟨?_,fun x u => P.unchanged hs x u _⟩
  simp only [reliable,P.unchanged hs]

theorem bill_le (hs : 1 ≤ s) (x : ι → ZMod 2) (u : Bool) :
    P.bill true x u ≤ ENNReal.ofReal (overhead s) * P.bill false x u := by
  have h0 := zero_le_one.trans (overhead_bounds hs).1
  unfold bill total
  rw [ENNReal.mul_iSup]
  apply iSup_mono
  intro n
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  simp only [eval,↓reduceIte,Bool.false_eq_true]
  rw [← ENNReal.ofReal_mul h0]
  exact ENNReal.ofReal_le_ofReal
    (fee_le hs W.noise x (P.tree x u n z) (P.bits x u n z) W.wpos.le W.γpos.le)

theorem transfers (hs : 1 ≤ s) (hf : P.finite false) :
    P.finite true ∧ worst (P.profile true) ≤ overhead s * worst (P.profile false) := by
  have hh (x u) : ENNReal.ofReal (overhead s) * P.bill false x u ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf x u)
  refine ⟨fun x u => ne_top_of_le_ne_top (hh x u) (P.bill_le hs x u),(worst_le _).mpr ?_⟩
  intro x u
  have ht := ENNReal.toReal_mono (hh x u) (P.bill_le hs x u)
  have h0 := zero_le_one.trans (overhead_bounds hs).1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h0] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (le_worst (P.profile false) x u) h0)

end Policy
end
end PaperMath.LocalParity
