module

public import PaperMath.Common.BridgeKernelLikelihood
public import PaperMath.Common.BridgeKernelExact

/-! B.8. Both inequalities for the stopped answer in the other world, with the final ledger on the original path. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment


namespace Residual

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (x y : ι → ZMod 2) (j : Fin m)

/-- The agent submits the block from x under input y, after all earlier
answers were correct. The target feedback has not yet been applied. -/
def selects : Set (Sample A E ι) :=
  X.P.eventualEvent (X.M.mulVec y) (X.answer x) j.val (observedBits y)
    (some (.chosen (X.answer x j.val)))

theorem wrong (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i) :
    selects X x y j ⊆ (X.G y (m-1))ᶜ := by
  rintro z hz hy
  have he := earlier_answers X.stage X.u x y j.val hprev
  obtain ⟨i,hi,hne⟩ := hdiff
  obtain ⟨n,H,o,hn,_⟩ := X.P.successTrace_witness _ _ _ _ z hz
  obtain ⟨l,K,r,hl,_⟩ := X.P.successTrace_witness _ _ _ _ z
    (X.P.success_subset_earlier _ _ _ j.val (by omega) _ hy)
  have h1 := X.P.chosen_stable z.1.1 (X.M.mulVec y) z.1.2 (X.answer x) j.val n (max n l)
    (le_max_left ..) [] [] z.2 (observedBits y) _ _ _ hn
  have h2 := X.P.chosen_stable z.1.1 (X.M.mulVec y) z.1.2 (X.answer y) j.val l (max n l)
    (le_max_right ..) [] [] z.2 (observedBits y) _ _ _ hl
  rw [prev_eq X.P _ _ _ _ (X.answer y) j.val _ _ _ (by simp [completed]) he] at h1
  have h := (PrefixTrace.chosen.inj (Option.some.inj (h1.symm.trans h2))).1
  exact hne ((blockAnswer_eq_iff X.stage X.u x y j.val).mp h i hi)

def changed := Finset.univ.filter fun i => (X.stage i).val = j.val ∧ x i ≠ y i

theorem appendix_B8 (C : X.Ledger) (hend : ∀ w, ∀ᵐ z ∂X.μ, ∃ H, endpoint C w z H)
    {δ : ℝ} (hr : X.Reliable δ) (he : X.M.mulVec x = X.M.mulVec y)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i) :
    (∫ z in X.G x j.val, (1/7:ℝ) ^ (∑ i ∈ changed X x y j, C.queries x z i) ∂X.μ) ≤
      X.μ.real (selects X x y j) ∧ X.μ.real (selects X x y j) ≤ δ := by
  refine ⟨?_,(measureReal_mono (wrong X x y j hprev hdiff)).trans (hr y)⟩
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries j.val (observedBits x) (observedBits y)
    (fun k hk => (observedBits_eq_iff x y k).mpr (hprev k hk))
  have h := choice_lower X.P X.measurable X.privateA X.privateE X.nonnegative X.le_one
    (X.M.mulVec x) (X.answer x) j.val (observedBits x) (observedBits y) _ hc X.low X.high
  rw [selects,← he]
  apply le_trans _ h
  apply le_of_eq
  apply setIntegral_congr_ae (X.measurable_G x j.val)
  filter_upwards [exact_tally X C hend x j _ hD] with z hz
  intro hg
  rw [← hz hg,tally_eq_sum]
  simp only [currentDifference,decide_eq_true_eq,ne_eq,observedBits_eq_iff,changed,Ledger.queries]

end Residual

end
end PaperMath.Bridge
