module

public import PaperMath.Appendix.N3

/-! N.13. A single tree and the full independent family of component indicators. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open scoped Classical
open Masked


namespace Components
variable {r q : ℕ} {E : Type*} (T : Components r q E)

theorem kernel_equiv : Nonempty ((Fin q → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker T.Q.mulVecLin) := by
  rw [T.kernel]
  exact ⟨LinearEquiv.ofInjective T.pull T.injective⟩

theorem kernel_card : Fintype.card (LinearMap.ker T.Q.mulVecLin) = 2^q := by
  obtain ⟨e⟩ := T.kernel_equiv
  rw [← Fintype.card_congr e.toEquiv,Fintype.card_fun,ZMod.card,Fintype.card_fin]

/-- A connected component, including the one-vertex case. -/
theorem tree (D : Components r 1 E) :
    D.Q.rank = r - 1 ∧
    (∀ x, D.Q.mulVec x = 0 ↔ x = 0 ∨ x = fun _ => 1) ∧
    Fintype.card (LinearMap.ker D.Q.mulVecLin) = 2 := by
  refine ⟨D.rank,?_,by simpa using D.kernel_card⟩
  intro x
  change x ∈ LinearMap.ker D.Q.mulVecLin ↔ _
  rw [D.kernel]
  constructor
  · rintro ⟨b,rfl⟩
    have h (i) : D.pull b i = b 0 := congrArg b (Subsingleton.elim (D.part i) 0)
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (b 0) with h0 | h1
    · exact Or.inl (funext fun i => (h i).trans h0)
    · exact Or.inr (funext fun i => (h i).trans h1)
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨fun _ => 1,rfl⟩

/-- The q component words form a basis, with coefficient k read at the
chosen vertex of component k. -/
theorem unique_offsets (x : Fin r → ZMod 2) :
    x ∈ orthogonal (rowSpace T.Q) ↔
      ∃! b : Fin q → ZMod 2, ∀ i, x i = b (T.part i) := by
  rw [orthogonal_rowSpace,T.kernel]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,fun _ => rfl,fun c hc => T.injective (funext fun i => (hc i).symm)⟩
  · rintro ⟨b,hb,_⟩
    exact ⟨b,funext fun i => (hb i).symm⟩
end Components

end
end PaperMath.Relational
