module

public import PaperMath.Common.CompleteRadius
public import PaperMath.Common.CheckVolume
public import PaperMath.Appendix.J3

/-! The actual independent binary power-check rows used in J.26.
On every syndrome, J.3 with received word zero is the same partial
decoder as in the correction-and-verification bound. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open scoped Classical
open BCH
variable {R t : ℕ}

abbrev Extension (R : ℕ) := GaloisField 2 (ell R)

structure PowerRows (R t : ℕ) where
  points : Fin R → Extension R
  injective : Function.Injective points
  nonzero : ∀ i, points i ≠ 0
  coord : (Fin t → Extension R) ≃ₗ[ZMod 2] (Fin (t*ell R) → ZMod 2)
  h : ℕ
  H : Matrix (Fin h) (Fin R) (ZMod 2)
  rank : H.rank = h
  rows : rowSpace H = rowSpace (PowerLocator.expanded points t coord)

theorem power_rows (hr : 1 ≤ R) (t : ℕ) : Nonempty (PowerRows R t) := by
  let K := Extension R
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ ell R := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (ell R) (ell_pos hr).ne'
  obtain ⟨a,ha,hn⟩ := exists_distinct_nonzero_points (K := K) R (by
    rw [hcard]; exact Nat.le_pow_clog (by decide) _)
  have hdim : Module.finrank (ZMod 2) K = ell R := GaloisField.finrank 2 (ell_pos hr).ne'
  let b : (Fin t → K) ≃ₗ[ZMod 2] (Fin (t*ell R) → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype,hdim])
  obtain ⟨H,_,hs,hh⟩ := exists_independent_row_matrix (rowSpace (PowerLocator.expanded a t b))
  exact ⟨⟨a,ha,hn,b,_,H,hh,hs⟩⟩

namespace PowerRows
variable (P : PowerRows R t)

theorem length_le : P.h ≤ t * ell R := by
  rw [← P.rank,Matrix.rank_eq_finrank_span_row]
  change Module.finrank (ZMod 2) (rowSpace P.H) ≤ _
  rw [P.rows]
  let B := PowerLocator.expanded P.points t P.coord
  exact B.rank_eq_finrank_span_row.symm.le.trans
    (B.rank_le_card_height.trans_eq (Fintype.card_fin _))

theorem separated : Correction.Separated P.H t :=
  PowerLocator.kernel_weight P.rows P.injective P.nonzero

theorem decoder :
    ∃ L : (Fin P.h → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2),
      (∀ s, P.H.mulVec (L s) = s) ∧
      ∀ s, Correction.decode P.H t s = PowerLocator.recover P.points t P.H L s 0 := by
  obtain ⟨L,hL⟩ := PowerLocator.right_section P.H (by rw [P.rank,Fintype.card_fin])
  refine ⟨L,hL,?_⟩
  intro s
  apply Option.ext
  intro e
  rw [Correction.decode_iff P.separated,
    PowerLocator.recover_iff P.rows P.injective P.nonzero L hL,sub_zero]

end PowerRows
end
end PaperMath.Complete
