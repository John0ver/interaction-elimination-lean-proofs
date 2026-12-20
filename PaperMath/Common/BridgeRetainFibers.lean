module

public import PaperMath.Common.BridgeRetainLaw

/-! M.1. Every conditional fiber, including those of preceding truth and signature, is computed from the original event measure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning


namespace Retention

variable {Ω ι σ : Type*} [MeasurableSpace Ω] [Fintype ι] {m : ℕ}

namespace Source
variable (R : Source Ω ι σ)

variable {α β : Type*}
abbrev forget (u : R.Pair) := (u.1,u.2.val)
abbrev point (ω : Ω) := (R.X ω,R.S ω)
def fiber (f : ((ι → ZMod 2) × σ) → α) (a : α) :=
  {ω | ω ∈ R.E ∧ f (R.point ω) = a}

theorem fiber_cover (f : ((ι → ZMod 2) × σ) → α) (a : α) :
    (⋃ u : R.Pair, if f (R.forget u) = a then R.atom u else ∅) =ᵐ[R.μ] R.fiber f a := by
  filter_upwards [R.support] with ω hω
  apply propext
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨u,hu⟩
    split at hu
    · rename_i h
      refine ⟨hu.1,?_⟩
      simp only [point,hu.2.1,hu.2.2]
      exact h
    · contradiction
  · rintro ⟨he,h⟩
    refine ⟨(R.X ω,⟨R.S ω,hω he⟩),?_⟩
    rw [ite_eq_left h]
    exact ⟨he,rfl,rfl⟩

theorem image_mass (f : ((ι → ZMod 2) × σ) → α) (a : α) :
    marginal (retainedLaw R.law) (fun u => f (R.forget u)) a =
      R.μ.real (R.fiber f a) / R.μ.real R.E := by
  let part := fun u : R.Pair => if f (R.forget u) = a then R.atom u else ∅
  have hm (u) : MeasurableSet (part u) := by
    unfold part
    split
    · exact R.measurable_atom _
    · exact MeasurableSet.empty
  have hsub (u) : part u ⊆ R.atom u := by unfold part; split <;> simp
  have hd : Pairwise (fun u v => Disjoint (part u) (part v)) :=
    fun u v h => Disjoint.mono (hsub u) (hsub v) (R.separate h)
  rw [← measureReal_congr (R.fiber_cover f a),measureReal_iUnion_fintype hd hm,
    Finset.sum_div,marginal]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : f (R.forget u) = a <;> simp [h,part,R.rate]

/-- Exact conditional law, including the convention zero on a null fiber. -/
theorem kernel (f : ((ι → ZMod 2) × σ) → α) (g : ((ι → ZMod 2) × σ) → β)
    (a : α) (b : β) :
    conditional (retainedLaw R.law) (fun u => f (R.forget u)) (fun u => g (R.forget u)) a b =
      R.μ.real (R.fiber (fun u => (f u,g u)) (a,b)) / R.μ.real (R.fiber f a) := by
  rw [conditional,R.image_mass f a]
  rw [R.image_mass (fun u => (f u,g u)) (a,b)]
  exact div_div_div_cancel_right₀ R.positive.ne' _ _

end Source
end Retention

end
end PaperMath.Bridge
