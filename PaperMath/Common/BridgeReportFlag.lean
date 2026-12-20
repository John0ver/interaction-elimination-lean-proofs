module

public import PaperMath.Common.BridgeViewAllLower
public import PaperMath.Appendix.H1

/-! H.3. First failure as a measurable stage label, with an entropy bound under the actual prior. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (x : Word ι) (z : Sample A E ι)

def flag : Option (Fin m) :=
  if h : ∃ j, z ∈ X.firstFailure x j then some h.choose else none

theorem flag_some (j : Fin m) : flag X x z = some j ↔ z ∈ X.firstFailure x j := by
  rw [flag]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,
      fun hj => X.firstFailure_unique x z _ j h.choose_spec hj⟩
  · rename_i h
    exact ⟨by simp,fun hj => (h ⟨_,hj⟩).elim⟩

theorem flag_none : flag X x z = none ↔ ∀ j, z ∉ X.firstFailure x j := by
  simp [flag]

theorem flag_success (hm : 1 ≤ m) : flag X x z = none ↔ z ∈ X.G x (m-1) := by
  rw [flag_none]
  constructor
  · intro h
    by_contra hn
    let F := Finset.univ.filter fun j : Fin m => z ∉ X.G x j.val
    have he : F.Nonempty := ⟨⟨m-1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    let k := F.min' he
    have hk : k ∈ F := F.min'_mem he
    apply h k
    refine ⟨(Finset.mem_filter.mp hk).2,?_⟩
    apply Set.mem_iInter.mpr
    intro i
    apply Set.mem_iInter.mpr
    intro hi
    by_contra hu
    exact hi.not_ge (F.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))
  exact fun hs j hj => X.firstFailure_subset x j hj hs

theorem flag_measurable (a : Option (Fin m)) : MeasurableSet {z | flag X x z = a} := by
  cases a with
  | some j =>
    simp only [flag_some,Set.ofPred_mem_eq]
    exact X.measurable_firstFailure x j
  | none =>
    have he : {z | flag X x z = none} = (⋃ i, X.firstFailure x i)ᶜ := by
      ext v
      simp [flag_none]
    rw [he]
    exact (MeasurableSet.iUnion (X.measurable_firstFailure x)).compl

def failureLaw (i : Fin m) :=
  ∑ x : Word ι, prior x * X.μ.real (X.firstFailure x i)

theorem failure_nn (i : Fin m) : 0 ≤ failureLaw X i :=
  Finset.sum_nonneg fun x _ => mul_nonneg (prior_pos x).le measureReal_nonneg

theorem failure_le {δ : ℝ} (hr : X.Reliable δ) : ∑ i, failureLaw X i ≤ δ := by
  unfold failureLaw
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ x : Word ι, prior x * δ)
  · apply Finset.sum_le_sum
    intro y _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (X.appendix_B52_failure hr y) (prior_pos y).le
  rw [← Finset.sum_mul,prior_sum,one_mul]

theorem entropy_flag (hm : 1 ≤ m) {δ : ℝ} (hr : X.Reliable δ) (hd : δ ≤ 1/8) :
    finiteEntropy (Acquisition.report (failureLaw X)) / Real.log 2 ≤
      Acquisition.entropy δ + δ * Real.logb 2 m :=
  (Acquisition.appendix_H3 (failureLaw X) (failure_nn X) hm rfl (failure_le X hr) hd).2

end Report

end
end PaperMath.Bridge
