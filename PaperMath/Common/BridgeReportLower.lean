module

public import PaperMath.Common.BridgeReportRate

/-! H.5. The actual finite decoder has exactly the first-failure mass as its erasure probability. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

theorem witness_error (hm : 1 ≤ m) :
    (∑ y, mix X (witness X) y *
      (if (index ι).symm (message X (witness X) y) ≠ none then (0:ℝ) else 1)) =
        ∑ i, failureLaw X i := by
  let v : Option (Fin m) → ℝ := fun j => if j = none then 0 else 1
  have he (y : Atom X (witness X)) :
      (if (index ι).symm (message X (witness X) y) ≠ none then (0:ℝ) else 1) =
        v (event X (witness X) y) := by
    rw [witness_eq X hm]
    cases event X (witness X) y <;> simp [v]
  simp_rw [he]
  rw [← marginal_expect _ _ v,mix_event,Fintype.sum_option]
  simp [v,Acquisition.report]

theorem witness_decodes (hm : 1 ≤ m) (y u : Atom X (witness X))
    (he : message X (witness X) y = message X (witness X) u)
    (hs : (index ι).symm (message X (witness X) y) ≠ none) : y.2 = u.2 := by
  have h := congrArg (index ι).symm he
  rw [witness_eq X hm,witness_eq X hm] at h
  rw [witness_eq X hm] at hs
  split_ifs at h with ha hb <;> simp_all

theorem appendix_H5 {δ : ℝ} (hm : 1 ≤ m) (hd : 0 < δ) (he : δ ≤ 1/8)
    (hr : X.Reliable δ) :
    (Fintype.card ι:ℝ) - Acquisition.entropy δ - δ*Fintype.card ι ≤ info X := by
  refine le_trans ?_ (le_csSup (rates_bounded X) (witness_mem X))
  have hc : Fintype.card (Word ι) = 2^Fintype.card ι := by
    change Fintype.card (ι → ZMod 2) = _
    rw [Fintype.card_fun,ZMod.card]
  apply Acquisition.appendix_H5 (mix X (witness X)) (mix_nn _ _) (mix_sum _ _)
    Prod.snd (message X (witness X)) (fun u => (index ι).symm u ≠ none) hc
    _ hd.le he _ (witness_decodes X hm)
  · intro x
    rw [mix_prior,prior,hc,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  · refine le_trans ?_ ((witness_error X hm).le.trans (failure_le X hr))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : (index ι).symm (message X (witness X) y) ≠ none <;> simp [h]

end Report

end
end PaperMath.Bridge
