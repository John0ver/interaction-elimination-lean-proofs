module

public import PaperMath.Common.BridgeViewTangent
public import PaperMath.Appendix.ARankSums

/-! B.46–B.48. Use the actual finite current block to select two distinct roots under the posterior. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def dist (μ : Measure Ω) (r : Ω → β) (u : β) : ℝ := μ.real {w | r w = u}

theorem dist_sum [Fintype β] (r : Ω → β) (hm : ∀ u, MeasurableSet {w | r w = u}) :
    ∑ u, dist μ r u = 1 := by
  let f := fun u => {w | r w = u}.indicator fun _ => (1:ℝ)
  have hi (u) : Integrable (f u) μ := (integrable_const _).indicator (hm u)
  have hp (u) : dist μ r u = ∫ w, f u w ∂μ := (integral_indicator_one (hm u)).symm
  have h (w) : ∑ u, f u w = 1 := by simp [f,Set.indicator]
  simp only [hp]
  rw [← integral_finsetSum _ (fun u _ => hi u)]
  simp only [h,integral_const,probReal_univ,one_smul]

abbrev Root (stage : ι → Fin m) (j : Fin m) :=
  {i // (stage i).val = j.val} → ZMod 2

def restrictRoot (stage : ι → Fin m) (j : Fin m) (x : ι → ZMod 2) : Root stage j :=
  fun i => x i.val

theorem root_card [Fintype ι] (stage : ι → Fin m) (j : Fin m)
    (hb : stageWidth stage j ≤ 4) : Fintype.card (Root stage j) ≤ 16 := by
  unfold Root
  rw [Fintype.card_fun,ZMod.card]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (by decide)

theorem root_ne (stage : ι → Fin m) (j : Fin m) (x y : ι → ZMod 2) (u : Bool)
    (hne : restrictRoot stage j x ≠ restrictRoot stage j y) :
    blockAnswer stage u x j.val ≠ blockAnswer stage u y j.val := by
  intro h
  apply hne
  funext i
  exact (blockAnswer_eq_iff stage u x y j.val).mp h i.val i.property

theorem roots [Fintype ι] (stage : ι → Fin m) (j : Fin m)
    (r : Ω → Root stage j) (hm : ∀ u, MeasurableSet {w | r w = u})
    (hb : stageWidth stage j ≤ 4) (he : Real.log 2 / 2 ≤ finiteEntropy (dist μ r)) :
    ∃ u v, u ≠ v ∧ 1/16 ≤ μ.real {w | r w = u} ∧ 1/1024 ≤ μ.real {w | r w = v} :=
  TranscriptEntropy.two_heavy_roots (dist μ r) (fun _ => measureReal_nonneg)
    (dist_sum r hm) (root_card stage j hb) he

end ViewTest

end
end PaperMath.Bridge
