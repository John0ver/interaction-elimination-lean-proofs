module

public import PaperMath.Common.PowerCoefficients
public import PaperMath.Common.PowerEquation

/-! J.17–J.23. Every representative gives identical positive powers. The original square subsystem has unique coefficients in the given order. -/
@[expose] public section
namespace PaperMath.PowerLocator
noncomputable section
open scoped Classical
open Polynomial
variable {ι K : Type*} [Field K]

/-- At the true degree the equations with k = ν + j form a square system. -/
theorem key_equation_row (S : ℕ → K) (n : ℕ) (Λ : K[X]) (j : Fin n) :
    KeyEquation S n Λ (n+(j.val+1)) =
      S (n+(j.val+1)) +
        (coefficientMatrix S n).mulVec (fun i => Λ.coeff (i.val+1)) j := by
  unfold KeyEquation
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => Λ.coeff (i+1) * S (n+(j.val+1)-(i+1))) n]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem unique_coefficients [CharP K 2] {S : ℕ → K} {s : Finset ι} {a : ι → K} {t : ℕ}
    (hS : Represents S t a s) (hs : s.card ≤ t)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) :
    ∃! u : Fin s.card → K, ∀ j : Fin s.card,
      S (s.card+(j.val+1)) + (coefficientMatrix S s.card).mulVec u j = 0 := by
  let Λ := ∏ i ∈ s, (1 + C (a i) * X)
  let u : Fin s.card → K := fun i => Λ.coeff (i.val+1)
  have h : ∀ j : Fin s.card, S (s.card+(j.val+1)) +
      (coefficientMatrix S s.card).mulVec u j = 0 := by
    intro j
    rw [show u = _ from rfl, ← key_equation_row S s.card Λ j]
    exact (appendix_J21 hS hs hne).2.2 _ (by omega) (by omega)
  refine ⟨u,h,?_⟩
  intro v hv
  apply Matrix.mulVec_injective_iff_isUnit.mpr (appendix_J23_invertible hS hs ha hne)
  funext j
  exact add_left_cancel ((hv j).trans (h j).symm)

variable {r : ℕ} {ρ σ : Type*} [Fintype ρ] [Algebra (ZMod 2) K] [CharP K 2]

/-- The odd and even powers of the same label. Only positive powers enter. -/
theorem appendix_J18 {t : ℕ} {a : Fin r → K} {H : Matrix ρ (Fin r) (ZMod 2)}
    {coord : (Fin t → K) ≃ₗ[ZMod 2] (σ → ZMod 2)}
    (hrow : rowSpace H = rowSpace (expanded a t coord))
    (hr : H.rank = Fintype.card ρ) :
    ∃ B : Matrix σ ρ (ZMod 2), expanded a t coord = B * H ∧
      ∀ d, ∃ S : ℕ → K,
        (∀ j : Fin t, S (2*j.val+1) = coord.symm (B.mulVec d) j) ∧
        (∀ k, 1 ≤ k → 2*k ≤ 2*t → S (2*k) = S k ^ 2) ∧
        (∃ e, H.mulVec e = d) ∧ ∀ e, H.mulVec e = d → Represents S t a (binarySupport e) := by
  obtain ⟨L,hL⟩ := right_section H hr
  obtain ⟨B,hB,hBL⟩ := factor_rows hrow L hL
  refine ⟨B,hB,fun d => ⟨syndromes a L d,?_,?_,⟨L d,hL d⟩,
    fun _ he => syndromes_represent hrow L hL he⟩⟩
  · intro j
    rw [hBL,expanded_apply,LinearEquiv.symm_apply_apply,powerCheckLinearMap_apply,
      binaryPowerCheck_eq_support]
    rfl
  · exact fun k _ _ => supportPowerSum_double a (binarySupport (L d)) k

end
end PaperMath.PowerLocator
