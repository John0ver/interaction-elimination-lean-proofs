module

public import PaperMath.Common.BridgeRetainSource

/-! M.1. Preserve the original uniform world probabilities and every conditional expectation under compression. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning


namespace Retention

variable {Ω ι σ : Type*} [MeasurableSpace Ω] [Fintype ι] {m : ℕ}

namespace Source
variable (R : Source Ω ι σ)

/-- All off-event probability is carried at a dummy label with the
event bit cleared. No assertion is made about its observed signature. -/
def law : EventLaw ι ↥R.T := fun u b =>
  if b then R.μ.real (R.atom u)
  else if u.2 = Classical.choice R.nonempty then
    1/(Fintype.card (ι → ZMod 2):ℝ) - ∑ t : ↥R.T, R.μ.real (R.atom (u.1,t))
  else 0

theorem law_nonneg (u : R.Pair) (b : Bool) : 0 ≤ R.law u b := by
  unfold law
  split_ifs
  · exact measureReal_nonneg
  · exact sub_nonneg.mpr (R.row_le u.1)
  · exact le_rfl

theorem law_uniform (x : ι → ZMod 2) :
    (∑ t, ∑ b, R.law (x,t) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ) := by
  simp only [Fintype.sum_bool,law,Bool.false_eq_true,↓reduceIte,
    Finset.sum_add_distrib]
  simp

theorem event_mass : eventMass R.law = R.μ.real R.E := R.mass

theorem event_pos : 0 < eventMass R.law := R.event_mass.symm ▸ R.positive

theorem rate (u : R.Pair) :
    retainedLaw R.law u = R.μ.real (R.atom u) / R.μ.real R.E := by
  rw [retainedLaw,R.event_mass]
  rfl

theorem rate_pos (u : R.Pair) :
    0 < retainedLaw R.law u ↔ 0 < R.μ.real (R.atom u) := by
  rw [R.rate,lt_div_iff₀ R.positive,zero_mul]

theorem rate_nonneg (u : R.Pair) : 0 ≤ retainedLaw R.law u :=
  retainedLaw_nonneg _ R.law_nonneg u

theorem rate_total : ∑ u, retainedLaw R.law u = 1 :=
  retainedLaw_sum _ R.event_pos

/-- The compression is lossless on the retained event, including for
all real functions of the world and signature. -/
theorem expect (f : (ι → ZMod 2) → σ → ℝ)
    (hi : IntegrableOn (fun ω => f (R.X ω) (R.S ω)) R.E R.μ) :
    ∑ u : R.Pair, retainedLaw R.law u * f u.1 u.2.val =
      (∫ ω in R.E, f (R.X ω) (R.S ω) ∂R.μ) / R.μ.real R.E := by
  have hi' (u : R.Pair) : IntegrableOn (fun ω => f (R.X ω) (R.S ω)) (R.atom u) R.μ :=
    hi.mono_set (fun _ h => h.1)
  rw [← Measure.restrict_congr_set R.cover,
    integral_iUnion_fintype R.measurable_atom R.separate hi', Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : (R.atom u).EqOn (fun ω => f (R.X ω) (R.S ω)) (fun _ => f u.1 u.2.val) := by
    intro ω h
    simp only [h.2.1,h.2.2]
  rw [setIntegral_congr_fun (R.measurable_atom u) he,setIntegral_const,
    smul_eq_mul,R.rate,div_mul_eq_mul_div]

end Source
end Retention

end
end PaperMath.Bridge
