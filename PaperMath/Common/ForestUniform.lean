module

public import PaperMath.Appendix.N3

/-! N.14–N.17. The cutoffs for near-full rank, sublinear confidence and lower-bound separation are uniform in the number of blocks and the masks. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open scoped Classical
open Masked BCH Fees Filter Topology


theorem confidence_cancel {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    L m r / (((m*r:ℕ):ℝ)) = L 1 r / r := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : L m r = (m:ℝ) * L 1 r := by
    rw [L_eq,L_eq]
    unfold budget
    push_cast
    ring
  rw [he,Nat.cast_mul,mul_div_mul_left _ _ h]

theorem missing_cancel {m r : ℕ} (hm : 1 ≤ m) (T : Forest r (count r))
    (P : Mask m r (Fin (r-count r))) :
    (((Fintype.card (Pos m r) - (records T.Q P).rank : ℕ) : ℝ)) /
      Fintype.card (Pos m r) = (count r:ℝ) / r := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [T.null P,Masked.card,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ h]

/-- One width cutoff suffices simultaneously for every number of
blocks, every connected partition and every family of public masks. -/
theorem uniform_limits {ε : ℝ} (he : 0 < ε) (N : ℕ) (K : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ (m : ℕ) (T : Forest r (count r))
        (P : Mask m r (Fin (r-count r))) {γ : ℝ} (B : Setup m r γ),
      let W := B.job T.Q P
      N ≤ Fintype.card (Pos m r) - W.M.rank ∧
      (((Fintype.card (Pos m r) - W.M.rank : ℕ):ℝ)) / Fintype.card (Pos m r) < ε ∧
      W.L / Fintype.card (Pos m r) < ε ∧ W.residual / W.phi < ε ∧
      K * (W.w * W.L / (2 * Real.log 7) * W.residual) ≤ small * γ * W.phi := by
  obtain ⟨hn,hd,hl,ht,hg⟩ := limits (fun _ => 1) (fun _ => le_rfl)
  filter_upwards [hn.eventually (eventually_ge_atTop N),hd.eventually (gt_mem_nhds he),
    hl.eventually (gt_mem_nhds he),ht.eventually (gt_mem_nhds he),
    hg.eventually (eventually_ge_atTop K)] with r hr hd' hl' ht' hg'
  intro m T P γ B W
  refine ⟨?_,?_,?_,(T.ratio P B).1.trans_lt ht',?_⟩
  · change N ≤ Fintype.card (Pos m r) - (records T.Q P).rank
    rw [T.null P]
    exact hr.trans (Nat.le_mul_of_pos_left _ B.blocks)
  · rw [show W.M = records T.Q P from rfl,missing_cancel B.blocks T P]
    exact hd'
  · change L m r / Fintype.card (Pos m r) < ε
    rw [Masked.card,confidence_cancel B.blocks]
    simpa only [one_mul] using hl'
  · apply le_trans _ (T.gap P B)
    apply mul_le_mul_of_nonneg_right hg'
    have hl0 : 0 ≤ W.L := (Real.log_nonneg (by simpa only [le_add_iff_nonneg_left] using
       (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pos m r))) :
       (1:ℝ) ≤ (Fintype.card (Pos m r):ℝ)+1)).trans
       (Observation.regime_log_bound (show W.Regime from Or.inr (T.regime P B)))
    exact mul_nonneg (div_nonneg (mul_nonneg W.wpos.le hl0)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))) (workflowTker_nonneg _ _)

end
end PaperMath.Relational
