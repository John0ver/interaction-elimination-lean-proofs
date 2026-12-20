module

public import PaperMath.Common.BridgeViewAverage
public import PaperMath.Common.BridgeViewRoots

/-! B.46–B.51 for the actual continuation of any experiment, averaged over a joint posterior on complete hidden worlds and expert tapes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (a : A) (j : Fin m)
  (H : Public ι) (o : List (ι × Bool))
variable (x : Ω → ι → ZMod 2) (z : Ω → E)

/-- Data of a reached view. The posterior is joint on the full word
and the unobserved expert tape. The last three bounds concern only
the actual success, paid success and actual observations at finite cutoffs. -/
structure Reached (μ : Measure Ω) (h b e n : ℝ) : Prop where
  entry : completed H = j.val
  width : stageWidth X.stage j ≤ 4
  past : ∃ y, ∀ᵐ w ∂μ, X.earlier j (x w) = y
  fibers : ∀ r, MeasurableSet {w | restrictRoot X.stage j (x w) = r}
  entropy : h * Real.log 2 ≤ finiteEntropy (dist μ fun w => restrictRoot X.stage j (x w))
  wins : ∀ k, Integrable (fun w => win X a j k H o (x w) (z w)) μ
  unpaid : ∀ k, Integrable (fun w => noBit X a j k H o (x w) (z w)) μ
  observations : ∀ k, Integrable (fun w => calls X a j k H o (x w) (z w)) μ
  success : 1 - e ≤ ⨆ k : ℕ, ∫ w, win X a j k H o (x w) (z w) ∂μ
  payment : ∀ k, (∫ w, win X a j k H o (x w) (z w) -
    noBit X a j k H o (x w) (z w) ∂μ) ≤ b
  charge : ∀ k, (∫ w, calls X a j k H o (x w) (z w) ∂μ) ≤ n

/-- Derive the local logarithmic test directly from the protocol.
The two heavy roots and the comparison on their fibers are conclusions
of the argument, with no constraint on the future hidden coordinates. -/
theorem posterior {h b e n : ℝ} (P : Reached X a j H o x z μ h b e n)
    (hh : 1/2 ≤ h) (hs : b + e ≤ (1/1024)/2)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hn : 0 ≤ n) :
    0 < e ∧ Real.log ((1/1024) / (2 * e)) / (32 * Real.log 7) ≤ n := by
  let r (w : Ω) := restrictRoot X.stage j (x w)
  have hr : Real.log 2 / 2 ≤ finiteEntropy (dist μ r) := by
    apply le_trans _ P.entropy
    linarith only [mul_le_mul_of_nonneg_right hh
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  obtain ⟨u,v,huv,hu,hv⟩ := roots X.stage j r P.fibers P.width hr
  obtain ⟨past,hpast⟩ := P.past
  apply optimize hu hv hs hb he hn
  apply pass_horizon hu hv (fun k => ∫ w, win X a j k H o (x w) (z w) ∂μ) P.success
  intro t ht k
  have hw (w : Ω) : win X a j k H o (x w) (z w) ≤ 1 := by
    linarith only [win_bound X a j k H o (x w) (z w), X.error_nonneg a (z w) j k H o (x w)]
  refine average (D := fun w => X.beforePayment a (z w) j k H o (x w))
    (P.wins k) (P.unpaid k) (P.observations k) (Eventually.of_forall hw)
    (Eventually.of_forall fun w => noBit_bound X a j k H o (x w) (z w))
    (Eventually.of_forall fun w => calls_bound X a j k H o (x w) (z w))
    (P.fibers u) (P.fibers v) (by exact lt_of_lt_of_le (by norm_num) hv)
    (P.payment k) (P.charge k) ht ?_ ?_
  · exact Eventually.of_forall fun w => tree t (X.blockMask j) (X.answer (x w) j.val) H
      X.nonnegative X.le_one (observedBits (x w))
      (X.P.actualTrace a (X.M.mulVec (x w)) (z w) (X.answer (x w)) j.val k H o)
  · filter_upwards [hpast] with w hw
    intro hw'
    filter_upwards [hpast] with y hy
    intro hy'
    apply compare X a j k H o (x w) (x y) (z w) (z y) P.entry (hw.trans hy.symm)
    apply root_ne
    change r w = u at hw'
    change r y = v at hy'
    exact fun h => huv (hw'.symm.trans (h.trans hy'))

end ViewTest

end
end PaperMath.Bridge
