module

public import PaperMath.Common.StartNumerics
public import PaperMath.Common.ViewChain

/-! B.52. Under the original law the first failed stages are disjoint,
paid-stage indicators charge different bits, and each actual call is
charged to just one block. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter Transcript.Protocol
open scoped Classical
variable {ι ρ A E Ω β : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace Ω] {ν : Measure Ω}

theorem appendix_B52_paid (H : Ω → History β)
    (hi : Integrable (fun z => (paidLength (H z) : ℝ)) ν)
    (hm : ∀ j : Fin m, Integrable (fun z => bitStage (H z) j) ν) :
    (∑ j : Fin m, ∫ z, bitStage (H z) j ∂ν) ≤ ∫ z, (paidLength (H z) : ℝ) ∂ν := by
  rw [← integral_finsetSum Finset.univ (fun j _ => hm j)]
  exact integral_mono (integrable_finsetSum _ (fun j _ => hm j)) hi (fun z => bitStage_sum (H z))

namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

def firstFailure (x : ι → ZMod 2) (j : Fin m) : Set (Sample A E ι) :=
  (X.G x j.val)ᶜ ∩ ⋂ i : Fin m, ⋂ (_ : i < j), X.G x i.val

theorem measurable_firstFailure (x : ι → ZMod 2) (j : Fin m) :
    MeasurableSet (X.firstFailure x j) :=
  (X.measurable_G x j.val).compl.inter
    (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => X.measurable_G x i.val)))

theorem firstFailure_prefix (x : ι → ZMod 2) (z : Sample A E ι) (j : Fin m)
    (hj : z ∈ X.firstFailure x j) (i : Fin m) (hi : i < j) : z ∈ X.G x i.val :=
  Set.mem_iInter.mp (Set.mem_iInter.mp hj.2 i) hi

theorem firstFailure_unique (x : ι → ZMod 2) (z : Sample A E ι) (i j : Fin m)
    (hi : z ∈ X.firstFailure x i) (hj : z ∈ X.firstFailure x j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hi.1 (X.firstFailure_prefix x z j hj i h))
  · exact h
  · exact False.elim (hj.1 (X.firstFailure_prefix x z i hi j h))

theorem firstFailure_subset (x : ι → ZMod 2) (j : Fin m) :
    X.firstFailure x j ⊆ (X.G x (m-1))ᶜ := by
  intro z hz hf
  exact hz.1 (X.P.success_subset_earlier _ _ _ _ (by omega : j.val ≤ m - 1) _ hf)

theorem appendix_B52_failure {δ : ℝ} (hrisk : X.Reliable δ) (x : ι → ZMod 2) :
    (∑ j, X.μ.real (X.firstFailure x j)) ≤ δ := by
  let f (j : Fin m) := (X.firstFailure x j).indicator (fun _ => (1:ℝ))
  let g := (X.G x (m-1))ᶜ.indicator (fun _ => (1:ℝ))
  have hf (j) : Integrable (f j) X.μ :=
    (integrable_const _).indicator (X.measurable_firstFailure x j)
  have hg : Integrable g X.μ :=
    (integrable_const _).indicator (X.measurable_G x (m-1)).compl
  have hv (z) : ∑ j, f j z ≤ g z := by
    by_cases h : ∃ i, z ∈ X.firstFailure x i
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp [f,g,hi,X.firstFailure_subset x i hi]
      · intro j _ hj
        exact Set.indicator_of_notMem (fun hj' => hj (X.firstFailure_unique x z j i hj' hi)) _
      · simp
    · push Not at h
      simp only [f,Set.indicator_of_notMem (h _),Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) _
  have he (j) : (∫ z, f j z ∂X.μ) = X.μ.real (X.firstFailure x j) :=
    integral_indicator_one (X.measurable_firstFailure x j)
  have he' : (∫ z, g z ∂X.μ) = X.μ.real (X.G x (m-1))ᶜ :=
    integral_indicator_one (X.measurable_G x (m-1)).compl
  have h := integral_mono (integrable_finsetSum Finset.univ (fun j _ => hf j)) hg hv
  rw [integral_finsetSum _ (fun j _ => hf j),he'] at h
  simpa only [he] using h.trans (hrisk x)

theorem appendix_B52_calls (o : Ω → List (ι × Bool))
    (hm : ∀ j, Integrable (fun z => (tally (X.blockMask j) (o z) : ℝ)) ν) :
    (∑ j, ∫ z, (tally (X.blockMask j) (o z) : ℝ) ∂ν) =
      ∫ z, ∑ i : ι, (countAt i (o z) : ℝ) ∂ν := by
  rw [← integral_finsetSum Finset.univ (fun j _ => hm j)]
  simp only [sum_queries]
  simp only [← Nat.cast_sum,X.tally_partition]

end Experiment
end
end PaperMath.Observation
