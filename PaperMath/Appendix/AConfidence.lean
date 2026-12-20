module

public import PaperMath.Appendix.AExplicitConstants

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] {m : ℕ}

/-- The nonlinear geometric sum in (2.7), for the actual matrix and ordered blocks. -/
def workflowPhi (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) : ℝ :=
  ∑ j : Fin m, geometricF (stageKnowledge (rowSpace A) stage j.val)

/-- The residual certificate sum in (2.7), using the actual orthogonal knowledge spaces. -/
def workflowTker (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) : ℝ :=
  ∑ j : Fin m, tau 0
    (orthogonal (stageKnowledge (rowSpace A) stage j.val) :
      Set ({i // (stage i).val = j.val} → ZMod 2))

/-- The geometric branch of (2.8), independent of its external price-window condition. -/
def GeometricConfidenceBranch (R : ℕ) (phi P Tker L : ℝ) : Prop :=
  max (Real.log ((R : ℝ) + 1)) (P / (16 * phi)) ≤ L ∧ phi ≤ L + 2 * Tker

omit [Fintype ρ] in
theorem workflowTker_nonneg (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    0 ≤ workflowTker A stage := by
  exact Finset.sum_nonneg (fun _ _ => tau_nonneg _ _)

omit [Fintype ρ] in
theorem workflowPhi_le_card (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    workflowPhi A stage ≤ (Fintype.card ι : ℝ) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ =>
    (geometricF_le_geometricG (stageKnowledge (rowSpace A) stage j.val)).trans
      (geometricG_le_card (stageKnowledge (rowSpace A) stage j.val)))
  change workflowPhi A stage ≤ ∑ j : Fin m, (stageWidth stage j : ℝ) at hsum
  simpa only [← Nat.cast_sum, stageWidth_sum] using hsum

namespace RankSums

variable {κ : Type*} [Fintype κ]

/-- The first inequality in (A.20), for an arbitrary finite family of block widths. -/
theorem P_le_total_mul_log (r : κ → ℕ) :
    P r ≤ (∑ j, (r j : ℝ)) * Real.log ((∑ j, (r j : ℝ)) + 1) := by
  calc
    P r ≤ ∑ j, (r j : ℝ) * Real.log ((∑ k, (r k : ℝ)) + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.log_le_log (by positivity)
      have hjle : (r j : ℝ) ≤ ∑ k, (r k : ℝ) :=
        Finset.single_le_sum (fun k _ => Nat.cast_nonneg (r k)) hj
      linarith
    _ = _ := (Finset.sum_mul _ _ _).symm

end RankSums

/-- Every numerical step in (A.20), retaining the source constant 4. -/
theorem appendix_A20 (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j : Fin m, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (L : ℝ) (hL : (Fintype.card ι : ℝ) ≤ L) :
    RankSums.P (stageWidth stage) ≤
        (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) + 1) ∧
    (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) + 1) ≤
        (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ) ∧
    (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ) ≤
        4 * (Fintype.card ι : ℝ) * workflowPhi A stage ∧
    4 * (Fintype.card ι : ℝ) * workflowPhi A stage ≤ 16 * L * workflowPhi A stage := by
  have h := (appendix_A_rank_deficiency_sum A stage hr hR).2
  have hphi : 0 < workflowPhi A stage := h.phi_pos
  have hwidth : (∑ j : Fin m, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    exact_mod_cast stageWidth_sum stage
  have hR1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
  have hsqrt : Real.sqrt (Fintype.card ι : ℝ) ≤ 4 * workflowPhi A stage := by
    have hlo : RankSums.Q (stageWidth stage) / 3 ≤ workflowPhi A stage := h.lower
    linarith [h.sqrt_le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hwidth] using RankSums.P_le_total_mul_log (stageWidth stage)
  · exact mul_le_mul_of_nonneg_left (log_one_add_le_sqrt hR1) (Nat.cast_nonneg _)
  · nlinarith [mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg (Fintype.card ι))]
  · have hmul := mul_le_mul_of_nonneg_right hL hphi.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hphi.le]

/-- The confidence scale L≥R implies the geometric branch of (2.8). -/
theorem geometricConfidence_of_length (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j : Fin m, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (L : ℝ) (hL : (Fintype.card ι : ℝ) ≤ L) :
    GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
      (RankSums.P (stageWidth stage)) (workflowTker A stage) L := by
  have h := appendix_A20 A stage hr hR L hL
  have hphi : 0 < workflowPhi A stage := (appendix_A_rank_deficiency_sum A stage hr hR).2.phi_pos
  have hP : RankSums.P (stageWidth stage) ≤ 16 * L * workflowPhi A stage :=
    h.1.trans (h.2.1.trans (h.2.2.1.trans h.2.2.2))
  have hR1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
  refine ⟨max_le ?_ ?_, ?_⟩
  · exact (log_one_add_le_sqrt hR1).trans
      ((Real.sqrt_le_self_iff.mpr (Or.inr hR1)).trans hL)
  · apply (div_le_iff₀ (by positivity : 0 < 16 * workflowPhi A stage)).mpr
    nlinarith
  · linarith [workflowPhi_le_card A stage, workflowTker_nonneg A stage]

/-- The rank-deficiency scale from (A.19) implies the same geometric branch. -/
theorem geometricConfidence_of_rank_scale (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j : Fin m, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (L : ℝ)
    (hL : 9 * (((Fintype.card ι - A.rank : ℕ) : ℝ) + RankSums.Lambda (stageWidth stage)) ≤ L) :
    GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
      (RankSums.P (stageWidth stage)) (workflowTker A stage) L := by
  have h := appendix_A19 A stage hr hR L hL
  change max (Real.log ((Fintype.card ι : ℝ) + 1))
    (max (((Fintype.card ι - A.rank : ℕ) : ℝ) + workflowPhi A stage + 8)
      (RankSums.P (stageWidth stage) / workflowPhi A stage)) ≤ L at h
  obtain ⟨hlog, hrest⟩ := max_le_iff.mp h
  obtain ⟨hmiddle, hdiv⟩ := max_le_iff.mp hrest
  have hphi : 0 < workflowPhi A stage := (appendix_A_rank_deficiency_sum A stage hr hR).2.phi_pos
  have hphiL : workflowPhi A stage ≤ L := by
    have hd : (0 : ℝ) ≤ (Fintype.card ι - A.rank : ℕ) := Nat.cast_nonneg _
    linarith
  have hprod : RankSums.P (stageWidth stage) ≤ L * workflowPhi A stage :=
    (div_le_iff₀ hphi).mp hdiv
  refine ⟨max_le hlog ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 16 * workflowPhi A stage)).mpr
    nlinarith [mul_nonneg (hphi.le.trans hphiL) hphi.le]
  · linarith [workflowTker_nonneg A stage]

/-- Either explicit scale stated after (A.20) satisfies the geometric regime in (2.8). -/
theorem appendix_A_regime_sufficient (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j : Fin m, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (L : ℝ)
    (hL : (Fintype.card ι : ℝ) ≤ L ∨
      9 * (((Fintype.card ι - A.rank : ℕ) : ℝ) + RankSums.Lambda (stageWidth stage)) ≤ L) :
    GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
      (RankSums.P (stageWidth stage)) (workflowTker A stage) L := by
  rcases hL with hL | hL
  · exact geometricConfidence_of_length A stage hr hR L hL
  · exact geometricConfidence_of_rank_scale A stage hr hR L hL

end
end PaperMath
