module

public import PaperMath.Common.BridgeViewAllInclude
public import PaperMath.Common.BridgeViewAllTotals
public import PaperMath.Common.BridgeViewAllPast
public import PaperMath.Common.BridgeViewPairLower

/-! The paper’s full conditional accounting for Proposition B.6 at the actual protocol, with no separate view hypotheses. -/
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

namespace EndView

variable (hb : ∀ j, stageWidth X.stage j ≤ 4)

def bounded (d : Quantity) (v : Point A E ι m) := BddAbove (Set.range fun k => level X d k v)

theorem nonnegative {d : Quantity} {v : Point A E ι m} (h : bounded X d v) :
    0 ≤ expected X d v :=
  (view_bounds X (capped X d 0) 0 v).1.trans (le_ciSup h 0)

theorem appendix_B51 (v : Point A E ι m) (ha : bounded X .paid v) (hn : bounded X .queries v)
    (hh : 1/2 ≤ (realized X hb v).entropy)
    (he : expected X .paid v + (realized X hb v).error ≤ (1/1024)/2) :
    0 < (realized X hb v).error ∧
    Real.log ((1/1024)/(2*(realized X hb v).error))/(32*Real.log 7) ≤ expected X .queries v := by
  have hp : (realized X hb v).paid ≤ expected X .paid v := by
    rw [paid_eq]
    exact ciSup_le fun k => (debit_level X k v).trans (le_ciSup ha k)
  have hq (k) := (work_level X k v).trans (le_ciSup hn k)
  have hf : (realized X hb v).finite := by
    refine ⟨expected X .queries v,?_⟩
    rintro _ ⟨k,rfl⟩
    exact hq k
  obtain ⟨hpos,hlo⟩ := PairLaw.local_bound X v.1 v.2.1 v.2.2 (hb v.2.1) hf hh
    ((add_le_add hp le_rfl).trans he)
  exact ⟨hpos,hlo.trans (ciSup_le hq)⟩

variable (C : X.Ledger) {w γ K δ : ℝ}

include hb in
/-- B.56 from the full conditional paid-stage probability and the full
conditional mean observation count, including paths that failed. -/
theorem appendix_B56 (hend : terminates X C)
    (hstage : ∀ j, 1 ≤ stageWidth X.stage j)
    (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hp : γ/2 ≤ w * Real.log (1/δ)) (hr : X.Reliable δ)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    γ * Fintype.card ι / 2^17 ≤ K := by
  have hm := (D2.block_count_bounds X.stage hstage (by omega)).2
  obtain ⟨fa,ha,_⟩ := full_expectation X .paid C hend hw hg hK
  obtain ⟨fn,hn,_⟩ := full_expectation X .queries C hend hw hg hK
  obtain ⟨hA,hE,hN⟩ := appendix_B52 X C hend hw hg hK hb hr
  have hG := View.measurable_good (entropy_measurable X hb)
    (expected_measurable X .paid) (error_measurable X hb)
  have ht := (views_mass X).trans (Nat.cast_le.mpr hm)
  have hcost := prices X C hw hg hK
  obtain ⟨hc,hu⟩ := fees_nonnegative X C
  refine View.appendix_B56 (entropy_int X hb) ha (error_int X hb) hn hG
    (Eventually.of_forall fun v => (realized X hb v).entropy_le)
    (fa.mono fun v hv => nonnegative X (d := .paid) (v := v) hv)
    (Eventually.of_forall fun v => (realized X hb v).error_nn)
    (fn.mono fun v hv => nonnegative X (d := .queries) (v := v) hv)
    ht (entropy_lower X hb C hr hw.le hg hK) hA hE ?_
    (by exact_mod_cast hR) hd hL hw hg hp
    ((le_add_of_nonneg_right (mul_nonneg hw.le hu)).trans hcost) ?_
  · filter_upwards [ae_restrict_of_ae fa,ae_restrict_of_ae fn,ae_restrict_mem hG]
      with v hv hv' gv
    exact appendix_B51 X hb v hv hv' gv.1 gv.2
  rw [hN]
  exact (le_add_of_nonneg_left (mul_nonneg hg.le hc)).trans hcost

open Fees

theorem actual_lower {W : Workflow ι ρ m} {f : Profile ι} (P : Model W f) (b : Bool)
    (hp : W.γ/2 ≤ W.w * W.L) (hb : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    small * W.γ * Fintype.card ι ≤ worst f := by
  have h := appendix_B56 (P.X b) (by rw [P.stage b]; exact hb) (P.C b) (P.ends b)
    (by rw [P.stage b]; exact W.nonempty) W.large W.wpos W.γpos (P.view b).budget
    W.δpos hp (P.reliable b) hL
  unfold small
  linarith only [h]

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
