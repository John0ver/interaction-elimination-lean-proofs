module

public import PaperMath.Appendix.MRetention

/-! M.1. Split an arbitrary probability space into the finite retained pairs, without restricting signatures on the discarded event. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning


namespace Retention

variable {Ω ι σ : Type*} [MeasurableSpace Ω] [Fintype ι] {m : ℕ}

/-- The signature alphabet has no finiteness or countability restriction.
Only signature fibers on E need be measurable. -/
structure Source (Ω ι σ : Type*) [MeasurableSpace Ω] [Fintype ι] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  X : Ω → ι → ZMod 2
  S : Ω → σ
  E : Set Ω
  T : Finset σ
  event : MeasurableSet E
  measurable : ∀ x s, MeasurableSet {ω | ω ∈ E ∧ X ω = x ∧ S ω = s}
  uniform : ∀ x, μ.real {ω | X ω = x} = 1 / (Fintype.card (ι → ZMod 2) : ℝ)
  support : ∀ᵐ ω ∂μ, ω ∈ E → S ω ∈ T
  positive : 0 < μ.real E

namespace Source
variable (R : Source Ω ι σ)
instance prob : IsProbabilityMeasure R.μ := R.probability

abbrev Pair := (ι → ZMod 2) × ↥R.T

def atom (u : R.Pair) := {ω | ω ∈ R.E ∧ R.X ω = u.1 ∧ R.S ω = u.2.val}

theorem measurable_atom (u : R.Pair) : MeasurableSet (R.atom u) :=
  R.measurable u.1 u.2.val

theorem unique {u v : R.Pair} {ω : Ω} (hu : ω ∈ R.atom u) (hv : ω ∈ R.atom v) : u = v :=
  Prod.ext (hu.2.1.symm.trans hv.2.1) (Subtype.ext (hu.2.2.symm.trans hv.2.2))

theorem separate : Pairwise (fun u v => Disjoint (R.atom u) (R.atom v)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hu hv => h (R.unique hu hv)

theorem cover : (⋃ u, R.atom u) =ᵐ[R.μ] R.E := by
  filter_upwards [R.support] with ω hω
  apply propext
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => h.1,fun he => ⟨(R.X ω,⟨R.S ω,hω he⟩),he,rfl,rfl⟩⟩

theorem mass : ∑ u, R.μ.real (R.atom u) = R.μ.real R.E := by
  rw [← measureReal_iUnion_fintype R.separate R.measurable_atom (fun _ => measure_ne_top _ _)]
  exact congrArg ENNReal.toReal (measure_congr R.cover)

theorem nonempty : Nonempty ↥R.T := by
  by_contra h
  have hh : IsEmpty ↥R.T := not_nonempty_iff.mp h
  have h₀ := R.positive
  rw [← R.mass] at h₀
  simp [Pair] at h₀

theorem row_le (x : ι → ZMod 2) :
    ∑ t : ↥R.T, R.μ.real (R.atom (x,t)) ≤ 1 / (Fintype.card (ι → ZMod 2) : ℝ) := by
  have hd : Pairwise (fun t t' : ↥R.T => Disjoint (R.atom (x,t)) (R.atom (x,t'))) :=
    fun t t' hn => R.separate (fun h => hn (congrArg Prod.snd h))
  rw [← measureReal_iUnion_fintype hd (fun t => R.measurable_atom (x,t))
    (fun _ => measure_ne_top _ _),← R.uniform x]
  refine measureReal_mono ?_
  intro ω h
  obtain ⟨_,hω⟩ := Set.mem_iUnion.mp h
  exact hω.2.1

end Source

end Retention

end
end PaperMath.Bridge
