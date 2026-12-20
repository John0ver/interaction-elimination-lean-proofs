module

public import PaperMath.Appendix.H2
public import PaperMath.Common.CoordinateCells

/-! Equation H.10. With an identically zero record every actual
ongoing policy pays the residual fee, at arbitrary positive prices. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open Observation LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {b : Bool} {S : Classes ι}
universe a e

omit [Fintype ι] in
theorem null_rows (M : Matrix ρ ι (ZMod 2)) (h : M = 0) : rowSpace M = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [h]
  exact (⊥ : Submodule (ZMod 2) (ι → ZMod 2)).zero_mem

theorem null_geometry (hM : W.M = 0) :
    W.phi = Fintype.card ι ∧ W.psi = Fintype.card ι := by
  have h (j : Fin m) : stageKnowledge (rowSpace W.M) W.stage j.val = ⊥ := by
    simp [stageKnowledge,prefixKnowledge,null_rows _ hM]
  have e : (∑ j, (stageWidth W.stage j : ℝ)) = Fintype.card ι :=
    (Nat.cast_sum (R := ℝ) Finset.univ (stageWidth W.stage)).symm.trans
      (congrArg Nat.cast (stageWidth_sum W.stage))
  simp only [phi,psi,workflowPhi,workflowG,h,geometricF_bot,geometricG_bot]
  exact ⟨e,e⟩

theorem Presentation.null_lower (Z : W.Presentation f b) (hM : W.M = 0)
    (hL : Real.log 17 ≤ W.L) :
    W.w * W.L / (2 * Real.log 7) * Fintype.card ι ≤ worst f := by
  have h := Z.C.fee_with_communication Z.X.M Z.X.full_record_bits W.wpos W.γpos
    Z.budget W.δpos hL Z.reliable 0
  rw [zero_residual _ _ (null_rows _ (Z.matrix_eq.trans hM))] at h
  exact (le_add_of_nonneg_left (mul_nonneg W.γpos.le (Z.C.meanPaid_nonneg _))).trans h

theorem null_scale (hM : W.M = 0) (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (h : ContainsSolo.{a,e} W S) (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    S.ad = S.pre ∧ S.pre = S.lin ∧
    W.w * W.L / (2 * Real.log 7) * Fintype.card ι ≤ S.ad ∧
    S.lin ≤ 200 * W.w * Fintype.card ι * W.L := by
  have hn : S.ongoing.Nonempty := ⟨_,S.initial_ongoing (S.linear_initial hm)⟩
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
  have hL : Real.log 17 ≤ W.L :=
    (Real.log_le_log (by norm_num) (by linarith : (17:ℝ) ≤ Fintype.card ι + 1)).trans hl
  obtain ⟨ha,hb⟩ := h.equal hM hn
  refine ⟨ha,hb,Fees.lower hn ?_,?_⟩
  · intro f hf
    obtain ⟨Z,_⟩ := h f hf
    exact (Z false).null_lower hM hL
  · exact (Fees.upper (fun v hv => h.nonnegative v
      (S.initial_ongoing (S.linear_initial hv))) hm).trans (W.logarithmic_majority hl).2.2.2

theorem appendix_H10 (hM : W.M = 0) (hl : (Fintype.card ι:ℝ) ≤ W.L)
    (h : ContainsSolo.{a,e} W S) (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    W.phi = Fintype.card ι ∧ W.psi = Fintype.card ι ∧
    S.ad = S.pre ∧ S.pre = S.lin ∧
    W.w * W.L / (2 * Real.log 7) * Fintype.card ι ≤ S.ad ∧
    S.lin ≤ 200 * W.w * Fintype.card ι * W.L := by
  have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < Fintype.card ι + 1)
  exact ⟨(null_geometry hM).1,(null_geometry hM).2,null_scale hM (by linarith) h hm⟩

theorem null_normalize (hM : W.M = 0) (hl : (Fintype.card ι:ℝ) ≤ W.L)
    (h : ContainsSolo.{a,e} W S) (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    (W.w * W.L / W.γ) / (2 * Real.log 7) ≤ S.ad / (W.γ * W.phi) ∧
    S.lin / (W.γ * W.psi) ≤ 200 * (W.w * W.L / W.γ) := by
  obtain ⟨hf,hg,_,_,h1,h2⟩ := appendix_H10 hM hl h hm
  have hγ := W.γpos
  have hr : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by have := W.large; omega)
  rw [hf,hg,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact le_trans (by field_simp; ring_nf; exact le_rfl) h1
  · exact h2.trans (by field_simp; ring_nf; exact le_rfl)

end
end PaperMath.Fees.Workflow
