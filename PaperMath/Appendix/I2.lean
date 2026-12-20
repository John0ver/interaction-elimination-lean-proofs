module

public import PaperMath.Common.Orthogonality
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Lemma I.2, final PDF physical page 65. Exact adaptive coordinate
observations and full rank of every sufficient fixed linear record. -/
@[expose] public section
namespace PaperMath
namespace AddressFunction
noncomputable section
open scoped Classical
open Matrix

abbrev Address (k : ℕ) := Fin k → ZMod 2
abbrev Coordinate (k : ℕ) := Fin k ⊕ Address k
abbrev Input (k : ℕ) := Coordinate k → ZMod 2

def address {k : ℕ} (x : Input k) : Address k := fun i => x (Sum.inl i)
def value {k : ℕ} (x : Input k) : ZMod 2 := x (Sum.inr (address x))

/-- The final coordinate depends only on the already observed address bits. -/
def lastQuery {k : ℕ} (responses : Address k) : Coordinate k := Sum.inr responses

def observations {k : ℕ} (x : Input k) : Fin k ⊕ Unit → ZMod 2 :=
  Sum.elim (fun i => x (Sum.inl i)) (fun _ => x (lastQuery (address x)))

theorem exact_observations {k : ℕ} (x : Input k) :
    (∀ i, observations x (Sum.inl i) = x (Sum.inl i)) ∧
    observations x (Sum.inr ()) = x (lastQuery (fun i => observations x (Sum.inl i))) ∧
    observations x (Sum.inr ()) = value x ∧
    Fintype.card (Fin k ⊕ Unit) = k + 1 := by
  exact ⟨fun _ => rfl, rfl, rfl, by simp⟩

/-- Equation (I.7) for a kernel translation of a sufficient linear record. -/
theorem kernel_translation_identity {k : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (A : Input k →ₗ[ZMod 2] V) (g : V → ZMod 2)
    (hg : ∀ x, g (A x) = value x) {v : Input k} (hv : A v = 0)
    (a : Address k) (b : Address k → ZMod 2) :
    b a = b (a + address v) + v (Sum.inr (a + address v)) := by
  let x : Input k := Sum.elim a b
  have h : value x = value (x + v) := by
    rw [← hg x, ← hg (x + v), map_add, hv, add_zero]
  exact h

theorem kernel_zero {k : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (A : Input k →ₗ[ZMod 2] V) (g : V → ZMod 2)
    (hg : ∀ x, g (A x) = value x) {v : Input k} (hv : A v = 0) : v = 0 := by
  have hbeta : v (Sum.inr (address v)) = 0 := by
    have h := kernel_translation_identity A g hg hv 0 0
    simpa using h.symm
  have halpha : address v = 0 := by
    by_contra ha
    have h := kernel_translation_identity A g hg hv 0 (Pi.single 0 1)
    simp only [zero_add] at h
    simp [ha, hbeta] at h
  funext c
  cases c with
  | inl i => exact congrFun halpha i
  | inr a =>
    have h := kernel_translation_identity A g hg hv a 0
    simpa [halpha] using h.symm

theorem sufficient_record_injective {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (A : Input k →ₗ[ZMod 2] V) (g : V → ZMod 2)
    (hg : ∀ x, g (A x) = value x) : Function.Injective A := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro v hv
  exact (Submodule.mem_bot _).mpr (kernel_zero A g hg hv)

theorem sufficient_record_full_rank {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (A : Input k →ₗ[ZMod 2] V) (g : V → ZMod 2)
    (hg : ∀ x, g (A x) = value x) :
    Module.finrank (ZMod 2) (LinearMap.range A) = k + 2 ^ k := by
  rw [LinearMap.finrank_range_of_inj (sufficient_record_injective A g hg)]
  simp [Input, Coordinate, Address, ZMod.card]

/-- The original fixed-matrix rank statement. -/
theorem sufficient_matrix_full_rank {k : ℕ} {ρ : Type*} [Fintype ρ]
    (A : Matrix ρ (Coordinate k) (ZMod 2)) (g : (ρ → ZMod 2) → ZMod 2)
    (hg : ∀ x, g (A *ᵥ x) = value x) : A.rank = k + 2 ^ k := by
  exact sufficient_record_full_rank A.mulVecLin g hg

/-- Complete mathematical statement of I.2, including the concrete observation
scheme and the arbitrary-decoder fixed-record obstruction. -/
theorem appendix_I2 (k : ℕ) (_hk : 1 ≤ k) :
    (∀ x : Input k,
      (∀ i, observations x (Sum.inl i) = x (Sum.inl i)) ∧
      observations x (Sum.inr ()) = x (lastQuery (fun i => observations x (Sum.inl i))) ∧
      observations x (Sum.inr ()) = value x ∧
      Fintype.card (Fin k ⊕ Unit) = k + 1) ∧
    ∀ (ρ : Type) [Fintype ρ] (A : Matrix ρ (Coordinate k) (ZMod 2))
      (g : (ρ → ZMod 2) → ZMod 2),
      (∀ x, g (A *ᵥ x) = value x) → A.rank = k + 2 ^ k := by
  exact ⟨exact_observations, fun _ _ A g hg => sufficient_matrix_full_rank A g hg⟩

end
end AddressFunction
end PaperMath
