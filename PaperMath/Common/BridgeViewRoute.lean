module

public import PaperMath.Common.BridgeViewAccount
public import PaperMath.Common.BridgeViewBudget
public import PaperMath.Common.BridgeViewFailure

/-! Proposition B.6 via the paper’s conditional starting-view argument on the full tape model. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (C : X.Ledger) {w γ K δ : ℝ}

theorem fees_nonnegative : 0 ≤ cost X C ∧ 0 ≤ queries X C := by
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (prior_pos x).le ?_,
    Finset.sum_nonneg fun x _ => mul_nonneg (prior_pos x).le
      (Finset.sum_nonneg fun i _ => ?_)⟩
  · exact integral_nonneg fun _ => Nat.cast_nonneg _
  · exact integral_nonneg fun _ => Nat.cast_nonneg _

/-- B.39–B.56. The opening measure, the posterior, all four conditional
quantities and all integrability statements are derived from the same
protocol and its actual terminal records. -/
theorem lower (hend : terminates X C)
    (hstage : ∀ j, 1 ≤ stageWidth X.stage j) (hb : ∀ j, stageWidth X.stage j ≤ 4)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hp : γ/2 ≤ w * Real.log (1/δ)) (hr : X.Reliable δ)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    γ * Fintype.card ι / 2^17 ≤ K := by
  have hm := (D2.block_count_bounds X.stage hstage (by omega)).2
  obtain ⟨hf,hn,hq⟩ := reads_total X hb C hw hg hK
  obtain ⟨ha,ha'⟩ := paid_total X hb C hend hw hg hK
  have ht := (views_mass X).trans (Nat.cast_le.mpr hm)
  have hcost := prices X C hw hg hK
  obtain ⟨hc,hu⟩ := fees_nonnegative X C
  exact ViewTest.integrate (realized X hb) hf (entropy_int X hb) ha (error_int X hb) hn
    (View.measurable_good (entropy_measurable X hb) (paid_measurable X hb) (error_measurable X hb))
    ht (entropy_lower X hb C hr hw.le hg hK) ha' (error_bound X hb hr)
    (by exact_mod_cast hR) hd hL hw hg hp
    ((le_add_of_nonneg_right (mul_nonneg hw.le hu)).trans hcost)
    ((mul_le_mul_of_nonneg_left hq hw.le).trans
      ((le_add_of_nonneg_left (mul_nonneg hg.le hc)).trans hcost))

open Fees

/-- The lower bound on each actual strategy in the original class,
via the realized conditional-view proof alone. -/
theorem model_lower {W : Workflow ι ρ m} {f : Profile ι} (P : Model W f) (b : Bool)
    (hp : W.γ/2 ≤ W.w * W.L) (hb : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    small * W.γ * Fintype.card ι ≤ worst f := by
  have h := lower (P.X b) (P.C b) (P.ends b)
    (by rw [P.stage b]; exact W.nonempty) (by rw [P.stage b]; exact hb)
    W.large W.wpos W.γpos (P.view b).budget W.δpos hp (P.reliable b) hL
  unfold small
  linarith only [h]

end Opening
end ViewTest

end
end PaperMath.Bridge
