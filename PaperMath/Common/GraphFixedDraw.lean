module

public import PaperMath.Common.GraphCoefficients
public import PaperMath.Appendix.L5

/-! L.5. A single rational certificate of success for a matrix of actual selected rows, valid for all true words. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open BSC JIsolation
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {g : ℕ} {δ : ℝ} {p : Fin r → ℝ}

theorem fixed_coefficients (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8)
    (P : Boundary D g) (B : RowBasis D) :
    let b := extra r (radius r δ)
    ∃ (C : Mat b B.rows) (S : Sketch P (B.drawOf b C))
      (e : Fin S.bits ↪ (Fin P.bits ⊕ Fin b)),
      S.H = (stack P (B.drawOf b C)).submatrix e id ∧
      failure S.H p (samples δ) ≤ 7/32 := by
  obtain ⟨R,hR⟩ := exceptional_bound h hp hd he
  obtain ⟨C,rfl⟩ := (B.draw_bijective _).2 R
  obtain ⟨S,e,heq⟩ := selected_sketch P (B.drawOf (extra r (radius r δ)) C)
  exact ⟨C,S,e,heq,(prob_mono (hp.flips_nonneg _)
    (fun w => S.exceptional (radius r δ) (errorWord w))).trans hR⟩

theorem rational_witness_L5 (h : HighGirth D g) (a : Fin r → ℚ)
    (hp : Noise (fun i => (a i:ℝ))) (hd : 0 < δ) (he : δ ≤ 1/8)
    (P : Boundary D g) (B : RowBasis D) :
    let b := extra r (radius r δ)
    ∃ (C : Mat b B.rows) (S : Sketch P (B.drawOf b C))
      (e : Fin S.bits ↪ (Fin P.bits ⊕ Fin b)),
      S.H = (stack P (B.drawOf b C)).submatrix e id ∧
      (∃ E : Mat S.bits n, S.H = E * D) ∧
      (S.H.rank:ℝ) ≤ P.bits + 8*(acquisition r (Real.log (1/δ)) + BCH.ell r) ∧
      failureQ S.H a (samples δ) ≤ 7/32 ∧ failureQ S.H a (samples δ) ≤ 1/4 ∧
      ∀ x, 3/4 ≤ ∑ w, wordObservationLaw (fun i => (a i:ℝ)) x (samples δ) w *
        if adjust S.H (S.H.mulVec x) (binaryMajorityWord w) = x then 1 else 0 := by
  obtain ⟨C,S,e,heq,hf⟩ := fixed_coefficients h hp hd he P B
  have ha : Accurate S.H (fun i => (a i:ℝ)) δ := hf.trans (by norm_num)
  have hq := (failure_test S.H a _).mp ha
  rw [failure_rational,show (7:ℝ)/32 = ((7/32:ℚ):ℝ) by norm_num,Rat.cast_le] at hf
  have hq' : failureQ S.H a (samples δ) ≤ 7/32 := hf
  refine ⟨C,S,e,heq,S.factor,?_,hq',hq,fun x => ha.pointwise _ (x := x) rfl⟩
  rw [S.full]
  have hs : (S.bits:ℝ) ≤ P.bits + (extra r (radius r δ):ℝ) := by exact_mod_cast S.size
  exact hs.trans (add_le_add le_rfl (extra_bound hd he (by have := h.wide; omega)))

end
end PaperMath.Graph
