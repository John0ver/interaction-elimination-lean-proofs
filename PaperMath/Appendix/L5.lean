module

public import PaperMath.Common.GraphExact
public import PaperMath.Common.GraphExceptions
public import PaperMath.Common.GraphEntropy

/-! Lemma L.5. A single matrix works simultaneously at every true word. The finite rational test, the uniform certificate, the observation count and the independent row bound are explicit. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open BSC JIsolation
variable {g b : ℕ} {δ : ℝ} {p : Fin r → ℝ} {H : Mat b r}

def Accurate (H : Mat b r) (p : Fin r → ℝ) (δ : ℝ) : Prop :=
  failure H p (samples δ) ≤ 1/4

theorem Accurate.pointwise (ha : Accurate H p δ) (s : Bits b) {x : Bits r}
    (hx : x ∈ Correction.cell H s) :
    3/4 ≤ ∑ w, wordObservationLaw p x (samples δ) w *
      if adjust H s (binaryMajorityWord w) = x then 1 else 0 := by
  change H.mulVec x = s at hx
  subst s
  have h := success_formula H p (samples_odd δ) x
  have hl : 3/4 ≤ 1 - failure H p (samples δ) := by unfold Accurate at ha; linarith
  apply (hl.trans_eq h.symm).trans_eq
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : adjust H (H.mulVec x) (binaryMajorityWord w) = x <;> simp [hw,flag]

theorem good_sketch (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8)
    (P : Boundary D g) :
    ∃ (R : Draw D (extra r (radius r δ))) (S : Sketch P R),
      failure S.H p (samples δ) ≤ 7/32 ∧ Accurate S.H p δ := by
  obtain ⟨R,hR⟩ := exceptional_bound h hp hd he
  obtain ⟨S⟩ := sketch_exists P R
  have hf : failure S.H p (samples δ) ≤ 7/32 :=
    (prob_mono (hp.flips_nonneg _) (fun w => S.exceptional (radius r δ) (errorWord w))).trans hR
  exact ⟨R,S,hf,hf.trans (by norm_num)⟩

theorem appendix_L5 (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8)
    (P : Boundary D g) :
    ∃ (R : Draw D (extra r (radius r δ))) (S : Sketch P R),
      LinearIndependent (ZMod 2) S.H.row ∧ rowSpace S.H ≤ rowSpace D ∧
      rowSpace P.H ≤ rowSpace S.H ∧ (∃ C : Mat S.bits n, S.H = C * D) ∧ Distance S.H g ∧
      (S.H.rank:ℝ) ≤ P.bits + 8*(acquisition r (Real.log (1/δ)) + BCH.ell r) ∧
      (samples δ:ℝ) ≤ 13000*Real.log (Real.log (1/δ)+1) ∧ Accurate S.H p δ ∧
      (∀ s x, x ∈ Correction.cell S.H s →
        IsCertificate x (Correction.cell S.H s) (fun _ => 1/(g:ℝ))) ∧
      (∀ x y, adjust S.H (S.H.mulVec x) y ∈ Correction.cell S.H (S.H.mulVec x)) ∧
      ∀ x, 3/4 ≤ ∑ w, wordObservationLaw p x (samples δ) w *
        if adjust S.H (S.H.mulVec x) (binaryMajorityWord w) = x then 1 else 0 := by
  obtain ⟨R,S,_,ha⟩ := good_sketch h hp hd he P
  refine ⟨R,S,S.independent,S.legal,S.retains,S.factor,S.distance,?_,samples_bound hd he,ha,
    fun s _ hx => S.distance.certificate h.gpos s hx,adjust_mem S.H,
    fun x => ha.pointwise _ (x := x) rfl⟩
  rw [S.full]
  have hs : (S.bits:ℝ) ≤ P.bits + (extra r (radius r δ):ℝ) := by exact_mod_cast S.size
  exact hs.trans (add_le_add le_rfl (extra_bound hd he (by have := h.wide; omega)))

end
end PaperMath.Graph
