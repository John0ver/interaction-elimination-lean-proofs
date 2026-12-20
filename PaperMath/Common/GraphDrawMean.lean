module

public import PaperMath.Common.GraphExact
public import PaperMath.Common.GraphExceptions

/-! L.31. The average decoding error over all draws, before selecting any fixed matrix. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {g : ℕ} {p : Fin r → ℝ} {δ : ℝ}

/-- The product law can be summed in either order, even when the readout
matrix is selected separately for each draw. -/
theorem outside_mean (D : Mat n r) (hp : Noise p) (s t : ℕ) :
    (∑ R, randomRows D (extra r t) R *
      prob (flips p s) (fun w => Outside R t (errorWord w))) ≤ 1/16 := by
  calc
    _ = ∑ w, flips p s w * prob (randomRows D (extra r t))
        (fun R => Outside R t (errorWord w)) := by
      simp only [prob,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ w, flips p s w * (1/16) := Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (outside_bound D t (errorWord w)) (hp.flips_nonneg _ _)
    _ = 1/16 := by rw [← Finset.sum_mul,flips_sum,one_mul]

theorem failure_union (hp : Noise p) (h : HighGirth D g) (hd : 0 < δ)
    (he : δ ≤ 1/8) (P : Boundary D g) {R : Draw D (extra r (radius r δ))} (S : Sketch P R) :
    failure S.H p (samples δ) ≤ 1/8 + 1/32 +
      prob (flips p (samples δ)) (fun w => Outside R (radius r δ) (errorWord w)) := by
  let A := fun w : Tape r (samples δ) => radius r δ < wt (errorWord w)
  let B := fun w : Tape r (samples δ) => Ambiguous D (errorWord w)
  let C := fun w : Tape r (samples δ) => Outside R (radius r δ) (errorWord w)
  have ht := hp.markov h.pos δ
  have hk := kernel_ambiguity h hp hd he
  have hn := hp.flips_nonneg (samples δ)
  rw [add_assoc]
  apply (prob_mono hn (fun w => S.exceptional (radius r δ) (errorWord w))).trans
  exact (prob_or hn A (fun w => B w ∨ C w)).trans
    (add_le_add (ht.1.trans ht.2) ((prob_or hn B C).trans
      (add_le_add (hk.1.trans hk.2.le) le_rfl)))

theorem equation_L31 (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8)
    (P : Boundary D g) (S : ∀ R : Draw D (extra r (radius r δ)), Sketch P R) :
    (∑ R, randomRows D (extra r (radius r δ)) R * failure (S R).H p (samples δ)) ≤
      1/8 + 1/32 + 1/16 ∧ (1:ℝ)/8 + 1/32 + 1/16 = 7/32 ∧ (7:ℝ)/32 < 1/4 := by
  refine ⟨?_,by norm_num,by norm_num⟩
  apply (Finset.sum_le_sum (s := Finset.univ) fun R _ =>
    mul_le_mul_of_nonneg_left (failure_union hp h hd he P (S R)) (rows_nonneg D _ R)).trans
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,rows_sum,one_mul]
  exact add_le_add le_rfl (outside_mean D hp _ _)

end
end PaperMath.Graph
