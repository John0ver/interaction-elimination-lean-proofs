module

public import PaperMath.Common.BCHExperiment

/-! F.36, F.44. The finite adaptive scheme uses exactly the mh
recorded bits. All expectations are under the actual whole-chain law. -/
@[expose] public section
namespace PaperMath.BCH.Setup
noncomputable section
open Masked Fees FixedLesson LinearStageExecution
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (B : Setup m r γ) (C : Code r) (Q : Mask m r (Fin C.h))

theorem appendix_F44 (P : (B.job C.H Q).Scheme (spaces C.H m)) (x : Pos m r → ZMod 2) :
    P.meanFee (γ * price m r) γ x =
      γ * ((m:ℝ)*C.h) + γ * price m r * P.meanCalls x ∧
    P.meanCalls x ≤ (2^34:ℝ) * (L m r * ((m:ℝ) * (r:ℝ) / distance r) +
      acq m r + L m r / (((m*r:ℕ):ℝ))^2) := by
  constructor
  · rw [P.meanFee_eq]
    change γ * size (stage := stage) (spaces C.H m) + _ = _
    rw [uniform_size C.H C.independent,Fintype.card_fin,Nat.cast_mul]
  · have h := P.record_expected_calls x
    change P.meanCalls x ≤ ∑ j, Bound (records C.H Q) stage (risk m r) j (spaces C.H m) at h
    rw [sum_bound _ _ _ _ (by rw [card]; exact le_trans (by decide : 1 ≤ 16) B.large),
      uniform_mass,uniform_P,card] at h
    apply h.trans
    have hn : 0 ≤ L m r :=
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (scale_nonneg _ _)).trans (appendix_F42 m B.pos).1
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add _ le_rfl
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hn
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left C.uniform (Nat.cast_nonneg m)

theorem coded_lesson :
    ∃ P : (B.job C.H Q).Scheme (spaces C.H m),
      P.lesson = rawLesson C.H Q C.independent ∧
      (B.job C.H Q).Performance P ((m:ℝ)*residualScale r) := by
  let W := B.job C.H Q
  obtain ⟨P,hl,hc⟩ := rawPlan C.H Q C.independent B.pos B.blocks B.large W.p W.noise
    W.δpos (log_bound B.blocks B.pos)
  have ha := B.coded_access C Q
  have ht : 1 ≤ (m:ℝ) * residualScale r := uniform_U (m := m) (r := r) ▸ W.one_le_uSum
  exact ⟨P,hl,P.lesson.matrix_independent,P.lesson.matrix_legal,P.lesson.record_factorization,
    P.lesson.matrix_rank,hc,P.record_risk B.blocks,
    scheme_upper P (le_trans (by decide : 1 ≤ 16) W.large) W.wpos.le W.γpos.le ha.2.1.2
      ht (C.charge B.pos) ha.2.2⟩

theorem coded_lower (f : Profile (Pos m r)) (b : Bool)
    (T : (B.job C.H Q).Presentation f b) :
    small * γ * ((m:ℝ) * Real.sqrt r / 4) ≤ worst f :=
  (mul_le_mul_of_nonneg_left (B.lower_phi C.H Q) (mul_nonneg small_pos.le B.positive.le)).trans
    (T.lower (B.matched_job C.H Q).1 (B.coded_regime C Q))

theorem coded_linear_lower (f : Profile (Pos m r)) (b : Bool)
    (T : (B.job C.H Q).LinearPresentation f b) :
    γ * ((m:ℝ)*residualScale r) / 1024 ≤ worst f := by
  rw [← uniform_U]
  exact T.U_lower (B.matched_job C.H Q).1 (B.coded_access C Q).1

theorem appendix_F36 :
    let W := B.job C.H Q
    (∀ f b, W.Presentation f b → small * γ * ((m:ℝ) * Real.sqrt r / 4) ≤ worst f) ∧
    (∃ T : W.Initial, worst (initialProfile T) ≤ D2.feeConstant * γ * W.phi ∧
      ∀ f b, W.Presentation f b →
        worst (initialProfile T) ≤ (D2.feeConstant / small) * worst f) ∧
    ∃ P : W.Scheme (spaces C.H m), P.lesson = rawLesson C.H Q C.independent ∧
      W.Performance P ((m:ℝ)*residualScale r) ∧
      ∀ f b, W.LinearPresentation f b →
        γ * ((m:ℝ)*residualScale r) / 1024 ≤ worst f ∧
        worst (W.schemeProfile P) ≤ 1024 * constant * worst f := by
  let W := B.job C.H Q
  have hp := B.matched_job C.H Q
  have hr := B.coded_regime C Q
  obtain ⟨T,_,ht,_⟩ := W.witnesses hp hr
  obtain ⟨P,he,hP⟩ := B.coded_lesson C Q
  have hu := (worst_le _).mpr ht
  refine ⟨B.coded_lower C Q,⟨T,hu,?_⟩,P,he,hP,?_⟩
  · intro f b Z
    apply hu.trans
    have hs := small_pos
    have hl := mul_le_mul_of_nonneg_left (Z.lower hp.1 hr) (div_nonneg large_pos.le hs.le)
    exact (le_of_eq (by unfold W; field_simp)).trans hl
  · intro f b Z
    have hl := B.coded_linear_lower C Q f b Z
    have ht : worst (W.schemeProfile P) ≤ constant * γ * ((m:ℝ)*residualScale r) :=
      Workflow.Performance.worst_le W hP
    exact ⟨hl,by linarith only [ht,mul_le_mul_of_nonneg_left hl constant_pos.le]⟩

end
end PaperMath.BCH.Setup
