module

public import PaperMath.Common.ExactCertificate

/-! F.7. Replacing log₂ by its integer floor gives a rational score.
The resulting cell has objective at most F+1. Subspace objectives are
already rational, so they need no rounding. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

def value (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) : ℚ :=
  Classical.choose (tau_rational z C)

theorem value_eq (z : ι → ZMod 2) (C : Set (ι → ZMod 2)) : (value z C:ℝ) = tau z C :=
  Classical.choose_spec (tau_rational z C)

def score (C : Set (ι → ZMod 2)) : ℚ :=
  Fintype.card ι - (Nat.log 2 C.toFinset.card : ℚ) +
    (∑ z ∈ C.toFinset, value z C) / C.toFinset.card

theorem score_bounds (C : Set (ι → ZMod 2)) :
    cellObjective C ≤ (score C:ℝ) ∧ (score C:ℝ) < cellObjective C + 1 := by
  have h : ⌊Real.logb 2 (C.toFinset.card:ℝ)⌋₊ = Nat.log 2 C.toFinset.card := by
    simpa using Real.natFloor_logb_natCast 2 C.toFinset.card
  have hu := Nat.lt_floor_add_one (Real.logb 2 (C.toFinset.card:ℝ))
  rw [h] at hu
  have hl : (Nat.log 2 C.toFinset.card:ℝ) ≤ Real.logb 2 (C.toFinset.card:ℝ) := by
    simpa using Real.natLog_le_logb C.toFinset.card 2
  unfold score cellObjective cellDeficit meanCertificate
  push_cast
  simp only [value_eq]
  constructor <;> linarith only [hl,hu]

theorem minimizer (W : Submodule (ZMod 2) (ι → ZMod 2)) (hr : 1 ≤ Fintype.card ι) :
    ∃ C, AdmissibleCell W C ∧ (∀ D, AdmissibleCell W D → score C ≤ score D) ∧
      geometricF W ≤ cellObjective C ∧ cellObjective C < geometricF W + 1 ∧
      geometricF W + 1 ≤ 2 * geometricF W := by
  let s := Finset.univ.filter (AdmissibleCell W)
  have hn : s.Nonempty := ⟨optimalCell W,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(optimalCell_spec W).1⟩⟩
  obtain ⟨C,hC,hmin⟩ := s.exists_min_image score hn
  have ha := (Finset.mem_filter.mp hC).2
  have hv D (hD : AdmissibleCell W D) := hmin D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩)
  have hl : (score C:ℝ) ≤ score (optimalCell W) := by
    exact_mod_cast hv _ (optimalCell_spec W).1
  exact ⟨C,ha,hv,geometricF_le ha,((score_bounds C).1.trans hl).trans_lt
    (score_bounds (optimalCell W)).2,by linarith [one_le_geometricF W hr]⟩

def linearScore (V : Submodule (ZMod 2) (ι → ZMod 2)) : ℚ :=
  Module.finrank (ZMod 2) V + value 0 (orthogonal V : Set (ι → ZMod 2))

theorem linearScore_eq (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    (linearScore V:ℝ) = linearObjective V := by simp [linearScore,linearObjective,value_eq]

theorem linear_minimizer (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ V ≤ W, (∀ U ≤ W, linearScore V ≤ linearScore U) ∧
      (linearScore V:ℝ) = geometricG W := by
  refine ⟨optimalSubspace W,(optimalSubspace_spec W).1,?_,linearScore_eq _⟩
  intro U hu
  rw [← Rat.cast_le (K := ℝ),linearScore_eq,linearScore_eq]
  exact (optimalSubspace_spec W).2 U hu

end
end PaperMath.RationalVertex
