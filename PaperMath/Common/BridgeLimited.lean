module

public import PaperMath.Common.BridgeLimitedCells
public import PaperMath.Common.BridgeWordLimit
public import PaperMath.Common.OddMajority

/-! Observation caps as a property of original transcript models, checked at every terminal history including histories of probability zero. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

/-- The number of reads at a real terminal history is bounded on every
tape. This strengthens almost-sure stopping. -/
def Model.Limited {f : Profile ι} (P : Model W f) (u : ℝ) : Prop :=
  ∀ b x z, ∃ H, endpoint (P.C b) x z H ∧ (((P.C b).reads x z).length : ℝ) ≤ u

theorem Strategy.limited [Fintype M] (P : Strategy W M) (h : P.Safe)
    {u : ℝ} (hc : P.Capped u) : (P.model h).Limited u := by
  intro b x z
  obtain ⟨H,hH,_⟩ := P.last_word b x z
  exact ⟨H,hH,hc b x z⟩

namespace Limited

def family (W : Workflow ι ρ m) (u : ℝ) : Classes ι where
  ongoing := { f | ∃ P : Model W f, P.Limited u }
  initial := { f | ∃ P : Model W f, P.Limited u ∧ P.initial }
  linear := { f | ∃ P : Model W f, P.Limited u ∧ Nonempty P.Linear }
  initial_ongoing := by rintro f ⟨P,h,_⟩; exact ⟨P,h⟩
  linear_initial := by rintro f ⟨P,h,⟨Q⟩⟩; exact ⟨P,h,_,Q.phase false⟩

theorem forget (W : Workflow ι ρ m) (u : ℝ) :
    (family W u).ongoing ⊆ (classes W).ongoing ∧
    (family W u).initial ⊆ (classes W).initial ∧
    (family W u).linear ⊆ (classes W).linear := by
  refine ⟨?_,?_,?_⟩
  · rintro f ⟨P,_⟩
    exact ⟨P⟩
  · rintro f ⟨P,_,h⟩
    exact ⟨P,h⟩
  · rintro f ⟨P,_,h⟩
    exact ⟨P,h⟩

variable [Fintype M]
theorem initial (P : Strategy W M) (h : P.Safe) {u : ℝ} (hc : P.Capped u) :
    P.fees ∈ (family W u).initial :=
  ⟨P.model h,P.limited h hc,_,P.phase h⟩

theorem linear (P : Strategy W M) (h : P.Safe) (L : P.Linear) {u : ℝ}
    (hc : P.Capped u) : P.fees ∈ (family W u).linear :=
  ⟨P.model h,P.limited h hc,⟨P.linearModel h L⟩⟩

abbrev policies (W : Workflow ι ρ m) := family W (allowance W)

open BoundedBlock

theorem short (W : Workflow ι ρ m) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    (Majority.lesson W (samples (Fintype.card ι) W.δ)).policy.Capped (allowance W) := by
  have hl : 0 ≤ W.L := (Real.log_nonneg (by simp : (1:ℝ) ≤ (Fintype.card ι:ℝ)+1)).trans hL
  have hr : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by
    have := W.large; omega)
  have hh : 0 ≤ 3 * Real.log (Fintype.card ι) *
      (1024 * W.L + C2.verificationRate (Fintype.card ι) W.L) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hr))
      (add_nonneg (by positivity) (C2.verificationRate_nonneg _ hl))
  intro b x z
  apply (Majority.cap W _ b x z).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (logarithmic_samples W.large W.δpos hL).2.trans
  unfold C2.observationRate
  change 200 * W.L ≤ _
  linarith only [hl,hh]

end Limited

end
end PaperMath.Bridge
