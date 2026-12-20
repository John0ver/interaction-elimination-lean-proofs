module

public import PaperMath.Common.DesignMinimum
public import PaperMath.Common.DesignEnvelope
public import PaperMath.Common.DesignCode

/-! The public choices of N.1–N.4 can all use the classes of actual policies. Both fee estimates are witnessed before observing the world. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

open Design

theorem actual_design (W : Workflow ι ρ m) (hp : W.Matched) (hr : W.Regime) :
    (Design.actual W hp hr).W = W ∧ (Design.actual W hp hr).S = classes W :=
  ⟨rfl,rfl⟩

/-- The record type may differ between matrices. Selection depends on
the public parameters alone. -/
theorem select_actual {κ : Type*} [Fintype κ] [Nonempty κ]
    (D : κ → Candidate ι m) (hc : ∀ i j, common (D i) (D j)) (k : κ) :
    let γ := (D k).W.γ
    let Φ := best (fun i => (D i).W.phi)
    let Ψ := best (fun i => (D i).W.psi)
    (∃ i, (D i).W.phi = Φ ∧ ∃ f ∈ (classes (D i).W).initial,
      worst f ≤ D2.feeConstant * γ * Φ) ∧
    (∃ j, (D j).W.psi = Ψ ∧ ∃ g ∈ (classes (D j).W).linear,
      worst g ≤ D2.feeConstant * γ * Ψ) := by
  have he (i) := (hc i k).2.2.2.1
  obtain ⟨i,hi⟩ := selected (fun i => (D i).W.phi)
  obtain ⟨j,hj⟩ := selected (fun j => (D j).W.psi)
  obtain ⟨f,hf,h1⟩ := (witnesses (D i).W (D i).prices (D i).regime).1
  obtain ⟨g,hg,h2⟩ := (witnesses (D j).W (D j).prices (D j).regime).2
  exact ⟨⟨i,hi,f,hf,((worst_le _).mpr h1).trans_eq (by rw [he i,hi])⟩,
    ⟨j,hj,g,hg,((worst_le _).mpr h2).trans_eq (by rw [he j,hj])⟩⟩

end
end PaperMath.Bridge
