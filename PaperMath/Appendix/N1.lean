module

public import PaperMath.Common.ParityPolicy
public import PaperMath.Theorem31

/-! N.1. First the adaptive transfer in the actual observable
histories. Then N.10 in the same presentation of primitive fees as
Theorem 3.1. Only the profile of the simulated policy is presented
to the primitive converse. No comparison inequality is assumed. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open Fees
open scoped ENNReal
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}

theorem simulation (hs : 1 ≤ s) (P : Policy W s) (hr : P.reliable false) :
    P.reliable true ∧
    (∀ x u, P.total true x u (fun n z r => P.bits x u n z r) =
      P.total false x u (fun n z r => P.bits x u n z r)) ∧
    (∀ x u, P.bill true x u ≤ ENNReal.ofReal (overhead s) * P.bill false x u) ∧
    (P.finite false → P.finite true ∧
      worst (P.profile true) ≤ overhead s * worst (P.profile false)) :=
  ⟨(P.preserves hs).1.mpr hr,(P.preserves hs).2,P.bill_le hs,P.transfers hs⟩

theorem divide (hs : 1 ≤ s) (P : Policy W s) (hf : P.finite false) {T : ℝ}
    (h : small * W.γ * T ≤ worst (P.profile true)) :
    small * W.γ / overhead s * T ≤ worst (P.profile false) := by
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' (zero_lt_one.trans_le (overhead_bounds hs).1)).mpr
    (h.trans (P.transfers hs hf).2)

theorem direct (hs : 1 ≤ s) (hp : W.Matched) (hr : W.Regime)
    (P : Policy W s) (hf : P.finite false) (u : Bool)
    (D : W.Presentation (P.profile true) u) :
    small * W.γ / overhead s * W.phi ≤ worst (P.profile false) :=
  divide hs P hf (D.lower hp.1 hr)

theorem linear (hs : 1 ≤ s) (hp : W.Matched) (hr : W.Regime)
    (P : Policy W s) (hf : P.finite false) (u : Bool)
    (D : W.LinearPresentation (P.profile true) u) :
    small * W.γ / overhead s * W.psi ≤ worst (P.profile false) :=
  divide hs P hf (D.common_lower hp.1 hr)

universe a e v w t

/-- Profile correspondence with the primitive interface, for the
comparison of infima. The policies supply the actual protocol rules,
not just an oracle for their fees. -/
structure Presented (W : Workflow ι ρ m) (s : ℕ) (S : Classes ι) : Prop where
  ongoing : ∀ f ∈ S.ongoing, ∃ P : Policy.{a,e} W s,
    P.reliable false ∧ P.finite false ∧ P.profile false = f ∧
      Nonempty (Workflow.Presentation.{v,w} W (P.profile true) false)
  linear : ∀ f ∈ S.linear, ∃ P : Policy.{a,e} W s,
    P.reliable false ∧ P.finite false ∧ P.profile false = f ∧
      Nonempty (Workflow.LinearPresentation.{t,_,_,v,w} W (P.profile true) false)

theorem appendix_N1 (hs : 1 ≤ s) (hp : W.Matched) (hr : W.Regime)
    (S : Classes ι) (hS : Presented W s S)
    (P : W.Initial) (Q : W.Linear)
    (hin : initialProfile P ∈ S.initial) (hlin : linearProfile Q ∈ S.linear) :
    (small * W.γ / overhead s * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧
      S.pre ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ / overhead s * W.psi ≤ S.lin ∧
      S.lin ≤ D2.feeConstant * W.γ * W.psi) ∧ S.pre ≤ S.lin := by
  apply S.compare _ _ hin hlin (fun x _ => P.expected_fee x) (fun x _ => Q.expected_fee x)
  · intro f hf
    obtain ⟨D,_,ht,rfl,⟨T⟩⟩ := hS.ongoing f hf
    exact direct hs hp hr D ht _ T
  · intro f hf
    obtain ⟨D,_,ht,rfl,⟨T⟩⟩ := hS.linear f hf
    exact linear hs hp hr D ht _ T

end
end PaperMath.LocalParity
