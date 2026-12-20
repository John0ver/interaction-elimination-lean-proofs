module

public import PaperMath.Common.BridgeReportClip
public import PaperMath.Common.BridgeReportAverage

/-! H.7. The countable law of the actual word and its exact nonempty atoms under clipping. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def mass (B : List Bool) : ℝ :=
  ∑ x : Word ι, prior x * X.μ.real {z | diary X x z = B}

theorem mass_nn (B : List Bool) : 0 ≤ mass X B :=
  Finset.sum_nonneg fun x _ => mul_nonneg (prior_pos x).le measureReal_nonneg

theorem word_law (x : Word ι) :
    HasSum (fun B => X.μ.real {z | diary X x z = B}) 1 := by
  let F := fun B => {z | diary X x z = B}
  have h : Pairwise (Function.onFun Disjoint F) := by
    intro B D hne
    exact Set.disjoint_left.mpr fun z hz hu => hne (Eq.trans (Eq.symm hz) hu)
  have hu : (⋃ B, F B) = Set.univ := by ext; simp [F]
  have he : (∑' B, X.μ (F B)) = 1 := by
    rw [← measure_iUnion h (diary_measurable X x),hu,measure_univ]
  have ht := ENNReal.hasSum_toReal (show (∑' B, X.μ (F B)) ≠ ⊤ by simp [he])
  rw [← ENNReal.tsum_toReal_eq (fun B => measure_ne_top X.μ (F B)),he,
    ENNReal.toReal_one] at ht
  exact ht

theorem mass_sum : HasSum (mass X) 1 := by
  have ht (x : Word ι) :
      HasSum (fun B => prior x * X.μ.real {z | diary X x z = B}) (prior x) := by
    simpa only [mul_one] using (word_law X x).mul_left (prior x)
  have h := hasSum_sum (s := Finset.univ) fun x _ => ht x
  rw [prior_sum] at h
  exact h

def content (B : List Bool) := Real.negMulLog (mass X B)

theorem content_nn (B : List Bool) : 0 ≤ content X B :=
  Real.negMulLog_nonneg (mass_nn X B) (le_hasSum (mass_sum X) B (fun D _ => mass_nn X D))

def clippedMass (K : Archive) (u : Shelf K) :=
  marginal (mix X (clipped A m K)) (message X (clipped A m K)) u

theorem clipped_exact (K : Archive) (u : Shelf K) (h : u.val ≠ []) :
    clippedMass X K u = mass X u.val := by
  let S := clipped A m K
  have he (B : List Bool) : keep K B = u ↔ B = u.val := by
    have hm := (Finset.mem_insert.mp u.property).resolve_left h
    by_cases hv : B ∈ K
    · rw [Subtype.ext_iff,keep_mem K hv]
    simp [Subtype.ext_iff,keep,hv,Ne.symm h,show B ≠ u.val from fun e => hv (e.symm ▸ hm)]
  rw [clippedMass,mix_marginal X S _ _ (fun x => observe_measurable X S x u)]
  apply Finset.sum_congr rfl
  intro x _
  change prior x * X.μ.real {z | keep K (diary X x z) = u} = _
  simp only [he]

end Report

end
end PaperMath.Bridge
