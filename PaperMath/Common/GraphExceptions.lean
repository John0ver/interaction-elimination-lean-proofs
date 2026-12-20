module

public import PaperMath.Common.GraphAmbiguity
public import PaperMath.Common.GraphSketch
public import PaperMath.Common.GraphDecoder

/-! L.31. The fixed draw is chosen for the distribution of the additive error, independently of all unknown words. For this draw the three exceptional events cover every possible wrong minimum-weight output. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g b : ℕ} {P : Boundary D g} {R : Draw D b} {p : Fin r → ℝ} {δ : ℝ}

def Exceptional (R : Draw D b) (t : ℕ) (e : Bits r) :=
  t < wt e ∨ Ambiguous D e ∨ Outside R t e

theorem Sketch.exceptional (S : Sketch P R) (t : ℕ) (e : Bits r)
    (h : nearest S.H (S.H.mulVec e) ≠ e) : Exceptional R t e := by
  let y := nearest S.H (S.H.mulVec e)
  have hy : S.H.mulVec y = S.H.mulVec e := (nearest_spec S.H e).1
  have hw : wt y ≤ wt e := ((nearest_spec S.H e).2 e rfl).1
  by_cases ht : t < wt e
  · exact Or.inl ht
  right
  by_cases hd : D.mulVec (e+y) = 0
  · exact Or.inl ⟨e+y,mt add_eq_zero.mp (Ne.symm h),hd,by
      rw [← add_assoc,add_self,zero_add]; exact hw⟩
  · exact Or.inr ⟨y,mem_smallWords.mpr (hw.trans (le_of_not_gt ht)),hd,
      S.miss (e+y) (by rw [Matrix.mulVec_add,hy,add_self])⟩

theorem fixed_draw (D : Mat n r) (hp : Noise p) (δ : ℝ) (t : ℕ) :
    ∃ R : Draw D (extra r t), prob (flips p (samples δ))
      (fun w => Outside R t (errorWord w)) ≤ 1/16 := by
  exact average_choice (randomRows D (extra r t)) (flips p (samples δ))
    (rows_nonneg _ _) (hp.flips_nonneg _) (rows_sum _ _) (flips_sum _ _)
    (fun R w => Outside R t (errorWord w)) (fun w => outside_bound D t (errorWord w))

theorem exceptional_bound (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8) :
    ∃ R : Draw D (extra r (radius r δ)), prob (flips p (samples δ))
      (fun w => Exceptional R (radius r δ) (errorWord w)) ≤ 7/32 := by
  obtain ⟨R,ho⟩ := fixed_draw D hp δ (radius r δ)
  let A := fun w : Tape r (samples δ) => radius r δ < wt (errorWord w)
  let B := fun w : Tape r (samples δ) => Ambiguous D (errorWord w)
  let C := fun w : Tape r (samples δ) => Outside R (radius r δ) (errorWord w)
  have ht := hp.markov h.pos δ
  have hk := kernel_ambiguity h hp hd he
  refine ⟨R,(prob_or (hp.flips_nonneg _) A (fun w => B w ∨ C w)).trans ?_⟩
  apply (add_le_add (ht.1.trans ht.2) (prob_or (hp.flips_nonneg _) B C)).trans
  apply (add_le_add le_rfl (add_le_add (hk.1.trans hk.2.le) ho)).trans
  norm_num

end
end PaperMath.Graph
