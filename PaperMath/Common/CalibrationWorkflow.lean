module

public import PaperMath.Common.CalibrationReveal

/-! Specialization to (F.1)–(F.5), including the rank-based entrance
to the geometric branch. Keep the overall price unit arbitrary. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal
noncomputable section
open Fees FixedLesson LinearStageExecution
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ) (hr : 64 ≤ r)
  (P : Mask m r (h r))

abbrev work := job B (Q r) P (even (Q r) P)

def target (m r : ℕ) : ℝ := 1 + (m:ℝ)*s r

theorem target_pos (m r : ℕ) : 1 ≤ target m r :=
  le_add_of_nonneg_right (by positivity)

theorem rank : (work B P).M.rank = m * h r :=
  Calibration.rank (Q r) P _ (Q_independent r)

theorem matched : (work B P).Matched := Calibration.matched B _ _ _

include hr

theorem d : (work B P).d = target m r := by
  rw [work,job_d B _ _ _ (Q_independent r),(half hr).2.2]
  rfl

omit hr in
theorem U_bounds :
    (work B P).uSum ≤ target m r ∧ target m r ≤ 2 * (work B P).uSum := by
  rw [work,job_U]
  exact ⟨(appendix_F5 m B.pos).2,(appendix_F5 m B.pos).1⟩

theorem geometry :
    (work B P).residual = target m r ∧
    (work B P).phi = 1 + (m:ℝ)*((s r:ℝ) +
      geometricF (⊤ : Submodule (ZMod 2) (Fin (h r) → ZMod 2))) ∧
    target m r ≤ (work B P).phi ∧ (work B P).phi ≤ (work B P).psi ∧
    (work B P).psi ≤ 5 * target m r := by
  have hphi : (work B P).phi = 1 + (m:ℝ) * geometricF (rowSpace (Q r)) :=
    phi _ _ _ (Q_independent r)
  have hpsi : (work B P).psi = 1 + (m:ℝ) * geometricG (rowSpace (Q r)) :=
    psi _ _ _ (Q_independent r)
  have ht : (work B P).residual = 1 + (m:ℝ) * Masked.residual (Q r) :=
    residual _ _ _ (Q_independent r)
  obtain ⟨htu,hf,_⟩ := split hr
  obtain ⟨hl,_,hu,hb⟩ := appendix_F2 hr
  refine ⟨by rw [ht,htu]; rfl,by rw [hphi,hf],?_,(work B P).phi_le_psi,?_⟩
  · rw [hphi,target]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m))
  · rw [hpsi,target]
    linarith only [mul_le_mul_of_nonneg_left (hu.trans hb) (Nat.cast_nonneg m)]

theorem confidence : 9 * ((work B P).d + RankSums.Lambda (stageWidth (work B P).stage))
    ≤ (work B P).L := by
  rw [d B hr P]
  change 9 * (1 + (m:ℝ)*s r + RankSums.Lambda
    (stageWidth (stage (m := m) (r := r)))) ≤ L m r
  have hn : 0 ≤ Λ m r := BCH.scale_nonneg _ _
  linarith only [(appendix_F4 m hr).2.2,hn,(price_bounds m B.pos).1]

theorem regime : (work B P).Regime :=
  Or.inr (geometricConfidence_of_rank_scale _ _ (work B P).nonempty
    (work B P).large _ (confidence B hr P))

theorem lower (f : Profile (Pos m r)) (b : Bool) (Z : (work B P).Presentation f b) :
    small * γ * target m r ≤ worst f :=
  (mul_le_mul_of_nonneg_left (geometry B hr P).2.2.1
    (mul_nonneg small_pos.le B.positive.le)).trans
      (Z.lower (matched B P).1 (regime B hr P))

omit hr in
theorem first_empty (D : (work B P).Lifts) :
    (work B P).checkFamily D 0 = ⊥ := by
  apply eq_bot_iff.mpr
  apply ((work B P).checkFamily_legal D 0).trans
  change stageKnowledge (rowSpace (records (Q r) P (even (Q r) P))) stage
    (0 : Fin (m+1)).val ≤ ⊥
  rw [knowledge _ _ _ (Q_independent r),zero_space]

theorem lesson (D : (work B P).Lifts) :
    let W := work B P
    ∃ T : W.Scheme (W.checkFamily D), T.Votes 0 ∧ W.Performance T (2 * target m r) ∧
      ∀ f b, W.Presentation f b →
        worst (W.schemeProfile T) ≤ (2 * constant / small) * worst f := by
  let W := work B P
  have ht := target_pos m r
  have hb : W.psi ≤ 5 * target m r := (geometry B hr P).2.2.2.2
  have ha : W.Access (2 * target m r) :=
    W.access_of_regime (matched B P) (regime B hr P) (by linarith)
  obtain ⟨E⟩ := LinearStageLessons.exists_data W.M W.stage _ (W.checkFamily_legal D)
  have hc : (∑ j, linearObjective (W.checkFamily D j)) ≤ 4 * (2 * target m r) := by
    apply (W.checkFamily_cost D).trans
    rw [show W.d = target m r from d B hr P]
    have hu : W.uSum ≤ target m r := (U_bounds B P).1
    linarith
  obtain ⟨T,_,hv,hp⟩ := W.with_vote (by linarith : 1 ≤ 2 * target m r) ha _ E
    0 first_width (first_empty B P D) hc
  refine ⟨T,hv,hp,?_⟩
  intro f b Z
  have hx : worst (W.schemeProfile T) ≤ constant * γ * (2 * target m r) :=
    Workflow.Performance.worst_le W hp
  apply hx.trans
  have hs := small_pos
  have hn := constant_pos
  have hz := lower B hr P f b Z
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_left hz hn.le]

end
end PaperMath.Calibration.Reveal
