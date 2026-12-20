module

public import PaperMath.Common.BridgeDesignPool

/-! N.2. Optimal geometric choices give actual protocols within the same universal factor of the best fees across all designs. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] {ρ : κ → Type*} {m : ℕ}

/-- Common public parameters; only the expert matrix and the type of
its row index may vary. Neither an optimal policy nor a common
minimizer for the nonlinear and linear designs is assumed. -/
theorem finite_N2 (W : ∀ i, Workflow ι (ρ i) m)
    (hp : ∀ i, (W i).Matched) (hr : ∀ i, (W i).Regime)
    (hc : ∀ i j, (W i).stage = (W j).stage ∧ (W i).p = (W j).p ∧
          (W i).w = (W j).w ∧ (W i).γ = (W j).γ ∧ (W i).δ = (W j).δ) (k : κ) :
    let γ := (W k).γ
    let Φ := best fun i => (W i).phi
    let Ψ := best fun i => (W i).psi
    let ad := best fun i => (classes (W i)).ad
    let pre := best fun i => (classes (W i)).pre
    let lin := best fun i => (classes (W i)).lin
    (small * γ * Φ ≤ ad ∧ ad ≤ pre ∧ pre ≤ D2.feeConstant * γ * Φ) ∧
    (small * γ * Ψ ≤ lin ∧ lin ≤ D2.feeConstant * γ * Ψ) ∧ pre ≤ lin ∧
    (∃ i, (W i).phi = Φ ∧ ∃ f ∈ (classes (W i)).initial,
       pre ≤ worst f ∧ worst f ≤ factor * ad) ∧
    (∃ j, (W j).psi = Ψ ∧ ∃ g ∈ (classes (W j)).linear,
       lin ≤ worst g ∧ worst g ≤ factor * lin) := by
  intro γ Φ Ψ ad pre lin
  let D := fun i => Design.actual (W i) (hp i) (hr i)
  have hcommon : ∀ i j, common (D i) (D j) := hc
  have h : (small * γ * Φ ≤ ad ∧ ad ≤ pre ∧ pre ≤ D2.feeConstant * γ * Φ) ∧
      (small * γ * Ψ ≤ lin ∧ lin ≤ D2.feeConstant * γ * Ψ) ∧ pre ≤ lin :=
    finite_design D hcommon k
  obtain ⟨⟨i,hi,f,hf,h1⟩,⟨j,hj,g,hg,h2⟩⟩ := select_actual D hcommon k
  have ha := h.1.1
  have hb := h.2.1.1
  rw [mul_assoc] at h1 h2 ha hb
  refine ⟨h.1,h.2.1,h.2.2,⟨i,hi,f,hf,?_,Design.compare h1 ha⟩,
    ⟨j,hj,g,hg,?_,Design.compare h2 hb⟩⟩
  · refine (best_le (fun i => (classes (W i)).pre) i).trans
      (Fees.upper (a := small * (W i).γ * (W i).phi) ?_ hf)
    intro v hv
    obtain ⟨P⟩ := (presented (W i)).ongoing _ ((classes (W i)).initial_ongoing hv)
    exact P.lower (hp i).1 (hr i)
  · refine (best_le (fun j => (classes (W j)).lin) j).trans
      (Fees.upper (a := small * (W j).γ * (W j).psi) ?_ hg)
    intro v hv
    obtain ⟨P⟩ := (presented (W j)).linear _ hv
    exact P.common_lower (hp j).1 (hr j)

end
end PaperMath.Bridge
