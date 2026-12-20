module

public import PaperMath.Common.BridgeTeaching

/-! Lossless fixed-width packing. Every tuple of stage labels is selected from the initial record and has a single public length. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

structure Codec (M : Type*) (q : ℕ) where
  write : M → List Bool
  parse : List Bool → M
  size : ∀ t, (write t).length = q
  recover : ∀ t, parse (write t) = t

namespace Codec

def pack [Fintype M] [Nonempty M] {q : ℕ} (h : Fintype.card M = 2 ^ q) : Codec M q :=
  let e : M ≃ (Fin q → Bool) := Fintype.equivOfCardEq (by simp [h])
  let f : M → List Bool := fun t => List.ofFn (e t)
  ⟨f,Function.invFun f,fun _ => List.length_ofFn,
    Function.leftInverse_invFun (List.ofFn_injective.comp e.injective)⟩

def bits (q : ℕ) : Codec (Fin q → ZMod 2) q :=
  pack (by simp [ZMod.card])

abbrev Labels (d : Fin m → ℕ) := ∀ j, Fin (d j) → ZMod 2

def labels (d : Fin m → ℕ) : Codec (Labels d) (∑ j, d j) :=
  pack (by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Finset.prod_pow_eq_pow_sum _ _ _)

def teaching {q : ℕ} (C : Codec M q) (encode : (ρ → ZMod 2) → M) (plan : M → Frame W) :
    Teaching W M := ⟨q,encode,C.write,C.parse,C.size,C.recover,plan⟩

end Codec

theorem count (W : Workflow ι ρ m) : 1 ≤ m ∧ m ≤ Fintype.card ι :=
  D2.block_count_bounds W.stage W.nonempty (by have := W.large; omega)

theorem evenly (W : Workflow ι ρ m) :
    ∑ _ : Fin m, W.δ / (m:ℝ) = W.δ := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (by have := (count W).1; omega : m ≠ 0)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ h]

end
end PaperMath.Bridge
