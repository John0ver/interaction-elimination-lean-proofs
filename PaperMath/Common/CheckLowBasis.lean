module

public import PaperMath.Common.CheckRowBasis
public import PaperMath.Common.LowCheckBits

/-! J.14. The two row-count inequalities, the exact shared kernel and its nontriviality in the large-q branch. -/
@[expose] public section
namespace PaperMath.Correction.RandomRows
noncomputable section
open scoped Classical
open ResidualChecks FiniteProductLaw
variable {ι : Type*} [Fintype ι] {R k t b : ℕ}
theorem nontrivial {H : Matrix (Fin b) (Fin R) (ZMod 2)} (hb : b < R) :
    LinearMap.ker H.mulVecLin ≠ ⊥ := by
  intro he
  have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
  simp at h
  omega

theorem low_basis {q : ℕ} {L : ℝ} (hr : 16 ≤ R) (hL : 2 ≤ L) (hl : L ≤ q)
    (hq : 1024 ≤ q) (hR : q^2 ≤ 4*R) :
    let t := lowRadius R q (width q)
    let b := checkBits R (2*t)
    b < R ∧ (b:ℝ) ≤ (R:ℝ)/(2*q) ∧ (R:ℝ)/(2*q) ≤ R/(2*L) ∧
    ∃ H₀ : Matrix (Fin b) (Fin R) (ZMod 2), Separated H₀ t ∧
      ∃ h ≤ b, ∃ H : Matrix (Fin h) (Fin R) (ZMod 2), H.rank = h ∧
        rowSpace H = rowSpace H₀ ∧ LinearMap.ker H.mulVecLin = LinearMap.ker H₀.mulVecLin ∧
        LinearMap.ker H.mulVecLin ≠ ⊥ ∧ Separated H t := by
  intro t b
  have ht : 1 ≤ t := (appendix_J11 hq (wide hq).1 (wide hq).2 hR).1
  have hv : (b:ℝ) ≤ (R:ℝ)/(2*q) := appendix_J14 hq hR
  have hr' : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have h₂ : (R:ℝ)/(2*q) ≤ R/(2*L) :=
    div_le_div_of_nonneg_left hr'.le (by linarith) (by linarith)
  have hb : b < R := by
    have h : (R:ℝ)/(2*L) < R :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    exact_mod_cast (hv.trans h₂).trans_lt h
  have h := check_pair (Fin R) ht (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  obtain ⟨H₀,hs,h,hle,H,hrank,hrow,hk,hsep⟩ := h
  exact ⟨hb,hv,h₂,H₀,hs,h,hle,H,hrank,hrow,hk,nontrivial (hle.trans_lt hb),hsep⟩

end
end PaperMath.Correction.RandomRows
