module

public import PaperMath.Common.BridgeRetainFibers

/-! M.1. The actual prefix and current block posteriors survive relabelling on the finite retained set. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning


namespace Retention

variable {Ω ι σ : Type*} [MeasurableSpace Ω] [Fintype ι] {m : ℕ}

namespace Source
variable (R : Source Ω ι σ)

variable (stage : ι → Fin m) (j : Fin m)
abbrev context := prefixView (σ := σ) stage j.val
abbrev block (u : (ι → ZMod 2) × σ) := currentRestriction stage j.val u.1
abbrev reveal (c : ↥R.T × (ι → ZMod 2)) := (c.1.val,c.2)

theorem before (c : ↥R.T × (ι → ZMod 2)) :
    marginal (retainedLaw R.law) (prefixView stage j.val) c =
      R.μ.real (R.fiber (context (σ := σ) stage j) (R.reveal c)) / R.μ.real R.E := by
  rcases c with ⟨s,a⟩
  rw [← R.image_mass]
  apply Finset.sum_congr rfl
  intro u _
  simp only [context,prefixView,reveal,Prod.mk.injEq,← Subtype.ext_iff]

theorem posterior (c : ↥R.T × (ι → ZMod 2))
    (z : {i // (stage i).val = j.val} → ZMod 2) :
    conditional (retainedLaw R.law) (prefixView stage j.val)
      (fun u => currentRestriction stage j.val u.1) c z =
      R.μ.real (R.fiber (fun u => (context stage j u,block stage j u)) (R.reveal c,z)) /
        R.μ.real (R.fiber (context stage j) (R.reveal c)) := by
  rw [← R.kernel (context stage j) (block stage j)]
  rcases c with ⟨s,a⟩
  unfold conditional
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    simp only [context,block,prefixView,reveal,Prod.mk.injEq,← Subtype.ext_iff]
  · apply Finset.sum_congr rfl
    intro u _
    simp only [context,prefixView,reveal,Prod.mk.injEq,← Subtype.ext_iff]

theorem before_pos (c : ↥R.T × (ι → ZMod 2)) :
    0 < marginal (retainedLaw R.law) (prefixView stage j.val) c ↔
      0 < R.μ.real (R.fiber (context stage j) (R.reveal c)) := by
  rw [R.before stage j c, lt_div_iff₀ R.positive,zero_mul]

end Source
end Retention

end
end PaperMath.Bridge
