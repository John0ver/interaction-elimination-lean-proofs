module

public import PaperMath.Common.BridgeViewAllLedger
public import PaperMath.Common.BridgeViewAllPosterior

/-! Joint limit of the truncation time and charge. The complete actual charge is recovered even on failing runs. -/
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

open scoped Topology
variable (d : Quantity) (C : X.Ledger) {w γ K : ℝ}
  (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)

def level (k : ℕ) := view X (capped X d k) k
def expected (v : Point A E ι m) := ⨆ k, level X d k v

theorem level_mono (v : Point A E ι m) : Monotone fun k => level X d k v :=
  fun _ _ h => view_inc X _ _ _ _ h (fun j q => capped_mono X d j h q) v

theorem expected_measurable : Measurable (expected X d) :=
  Measurable.iSup fun k => view_measurable X (capped X d k) k

include hend hw hg hK

theorem seen_le (i : Fin m) (x : Word ι) (k : ℕ) :
    (∫ z, seen X x i.val (capped X d k i) k z ∂X.μ) ≤ ∫ z, paidOut X d i x z ∂X.μ := by
  apply seen_upper
  intro n
  apply integral_mono_ae (path_int X _ _ _ _) (paidOut_int X d C hend hw hg hK i x)
  filter_upwards [hend x] with z hz
  obtain ⟨L,hl⟩ := hz
  exact (path_covered X d i x z C hl k n).trans_eq (paidOut_eq X d i x z C hl).symm

theorem seen_limit (i : Fin m) (x : Word ι) :
    Tendsto (fun k => ∫ z, seen X x i.val (capped X d k i) k z ∂X.μ) atTop
      (𝓝 (∫ z, paidOut X d i x z ∂X.μ)) := by
  have ht : Tendsto (fun k => ∫ z, path X x i.val (capped X d k i) k z ∂X.μ) atTop
      (𝓝 (∫ z, paidOut X d i x z ∂X.μ)) := by
    apply tendsto_integral_of_dominated_convergence (paidOut X d i x)
      (fun k => (path_int X x i.val (capped X d k i) k).aestronglyMeasurable)
      (paidOut_int X d C hend hw hg hK i x)
    · intro k
      filter_upwards [hend x] with z hz
      obtain ⟨L,hl⟩ := hz
      rw [Real.norm_of_nonneg (path_bounds X x i.val (capped X d k i) k z).1]
      exact (path_covered X d i x z C hl k k).trans_eq (paidOut_eq X d i x z C hl).symm
    filter_upwards [hend x] with z hz
    obtain ⟨L,hl⟩ := hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual_charge X d i x z C hl] with k hk
    exact (paidOut_eq X d i x z C hl).trans hk.symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun k => from_path X x i.val (capped X d k i) k) (seen_le X d C hend hw hg hK i x)

theorem level_limit :
    Tendsto (fun k => ∫ v, level X d k v ∂views X) atTop (𝓝 (rawTotal X d)) := by
  simp only [level,view_integral]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun x _ =>
    (seen_limit X d C hend hw hg hK i x).const_mul (prior x)

/-- The integral of a conditional charge equals the unconditional
charge, including the last partial stage. -/
theorem full_expectation :
    (∀ᵐ v ∂views X, BddAbove (Set.range fun k => level X d k v)) ∧
    Integrable (expected X d) (views X) ∧
    (∫ v, expected X d v ∂views X) = rawTotal X d := by
  have h (k) : (∫ v, level X d k v ∂views X) ≤ rawTotal X d := by
    rw [level,view_integral]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (seen_le X d C hend hw hg hK i x k) (prior_pos _).le
  have hi (k) : Integrable (level X d k) (views X) := view_int X _ _
  obtain ⟨hf,hu,hb⟩ := finite_limit (level X d)
    (fun k => view_measurable X _ _) hi (fun k v => (view_bounds X _ _ v).1)
    (level_mono X d) h
  refine ⟨hf,hu,le_antisymm hb ?_⟩
  apply le_of_tendsto (level_limit X d C hend hw hg hK)
  exact Eventually.of_forall fun k =>
    integral_mono_ae (hi k) hu (hf.mono fun _ hv => le_ciSup hv k)

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
