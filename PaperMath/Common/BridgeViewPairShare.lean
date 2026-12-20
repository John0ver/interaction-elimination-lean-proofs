module

public import PaperMath.Common.BridgeViewPairLevel

/-! B.48 and B.51. The three weighted inequalities follow directly from the root posterior. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

variable (x y : Word ι) (hb : stageWidth X.stage j ≤ 4)

theorem deficit (hk : key X z j x = key X z j y)
    (F : Word ι → ℝ) (hf : ∀ w, F w ≤ 1) {c : ℝ}
    (h : c ≤ 1 - ∫ w, F w ∂posterior X z j y) :
    mass X z j x y * c ≤ 1 - ∫ w, F w ∂ViewTest.Opening.law (key X z j) x := by
  have hm := mass_mul X z j x y hk (fun w => 1 - F w)
    (fun w => sub_nonneg.mpr (hf w))
  simp only [integral_sub (integrable_const _) Integrable.of_finite,
    integral_const,probReal_univ,one_smul] at hm
  have hp : 0 ≤ mass X z j x y := measureReal_nonneg
  exact (mul_le_mul_of_nonneg_left h hp).trans hm

/-- The mass excluded by the free event is covered by a paid success or a
failure, with no assumption on termination in the individual fiber. -/
theorem remainder (hk : key X z j x = key X z j y) :
    mass X z j x y * (1 - qA X z j y) ≤
      (slice X z j x hb).paid + (slice X z j x hb).error := by
  let s := slice X z j x hb
  suffices hv : (⨆ k, ∫ w, s.success k w ∂s.μ) ≤
      s.paid + 1 - mass X z j x y * (1 - qA X z j y) by
    change _ ≤ s.paid + (1 - ⨆ k, ∫ w, s.success k w ∂s.μ)
    linarith only [hv]
  apply ciSup_le
  intro k
  have ha : (∫ w, s.unpaid k w ∂posterior X z j y) ≤ qA X z j y := by
    have h := free_level X z j y k
    rw [integral_response X z j x y k _ hk] at h
    simp only [unpaidF,old,(same_state X z j x y hk.symm).1] at h
    exact h
  have hr : mass X z j x y * (1 - qA X z j y) ≤ 1 - ∫ w, s.unpaid k w ∂s.μ :=
    deficit X z j x y hk (s.unpaid k) (fun w =>
      (s.unpaid_le k w).trans (s.success_le k w)) (sub_le_sub_left ha 1)
  have hp : (∫ w, s.success k w - s.unpaid k w ∂s.μ) ≤ s.paid := le_ciSup s.paid_bdd k
  rw [integral_sub (s.success_int k) (s.unpaid_int k)] at hp
  linarith only [hp,hr]

/-- The error at a single root, weighted by its conditional mass, is
part of the total error of the view. -/
theorem error_share (hk : key X z j x = key X z j y) :
    mass X z j x y * err X z j y ≤ (slice X z j x hb).error := by
  let s := slice X z j x hb
  apply le_sub_comm.mpr
  apply ciSup_le
  intro k
  apply le_sub_comm.mp
  apply deficit X z j x y hk (s.success k) (s.success_le k)
  have he := failure_level X z j y k
  rw [integral_response X z j x y k _ hk] at he
  exact he

/-- The finite-horizon charge is averaged under the same root law as
the discount integral. -/
theorem count_share (hk : key X z j x = key X z j y) (hf : (slice X z j x hb).finite)
    (k : ℕ) :
    mass X z j x y * (∫ b, response X z j y k (countF X z j y) b ∂oneRun X z j y)
      ≤ (slice X z j x hb).reads := by
  let s := slice X z j x hb
  rw [integral_response X z j x y k _ hk]
  simp only [countF,old,(same_state X z j x y hk.symm).1]
  exact (mass_mul X z j x y hk (s.count k) (s.count_nn k)).trans (le_ciSup hf k)

end PairLaw
end ViewTest

end
end PaperMath.Bridge
