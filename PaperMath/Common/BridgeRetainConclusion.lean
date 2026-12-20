module

public import PaperMath.Common.BridgeRetainPosterior
public import PaperMath.Common.BridgeRetainInformation

/-! M.1 in full generality on the underlying space with the actual posterior support and conditional call integrals. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning


namespace Retention

variable {Ω ι σ : Type*} [MeasurableSpace Ω] [Fintype ι] {m : ℕ}

namespace Source
variable (R : Source Ω ι σ)

/-- The paper's conditional expectation B on the original space. -/
def B (n : ((ι → ZMod 2) × σ) → ι → ℝ) :=
  (∫ ω in R.E, ∑ i, n (R.point ω) i ∂R.μ) / R.μ.real R.E

theorem cost (n : ((ι → ZMod 2) × σ) → ι → ℝ)
    (hi : ∀ i, IntegrableOn (fun ω => n (R.point ω) i) R.E R.μ) :
    retainedCallMean R.law (fun u => n (R.forget u)) = R.B n := by
  apply R.expect (fun x s => ∑ i, n (x,s) i)
  exact integrable_finsetSum _ fun i _ => hi i

/-- M.1–M.3 on the original probability space. The posterior support
condition uses the ratio of actual joint-event probabilities. No
hypothesis on the values of S outside E is needed. -/
theorem appendix_M1 (stage : ι → Fin m) {M : ℕ} (hM : R.T.card ≤ M)
    (W : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2))
    (D : ∀ j : Fin m, (σ × (ι → ZMod 2)) → Set ({i // (stage i).val = j.val} → ZMod 2))
    (hD : ∀ j c, 0 < R.μ.real (R.fiber (context stage j) c) → AdmissibleCell (W j) (D j c))
    (hsupp : ∀ j c z, 0 < R.μ.real (R.fiber (fun u => (context stage j u,block stage j u)) (c,z)) /
      R.μ.real (R.fiber (context stage j) c) → z ∈ D j c)
    (n : ((ι → ZMod 2) × σ) → ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hi : ∀ i, IntegrableOn (fun ω => n (R.point ω) i) R.E R.μ)
    (hn : ∀ u, 0 < R.μ.real (R.fiber id u) → ∀ i, 0 ≤ n u i)
    (hsep : ∀ j u, 0 < R.μ.real (R.fiber id u) → ∀ b ∈ D j (context stage j u),
      b ≠ currentRestriction stage j.val u.1 →
      h ≤ ∑ i ∈ differingCoordinates (currentRestriction stage j.val u.1) b, n u i.val) :
    (∑ j : Fin m, geometricF (W j)) ≤
      4 * (Real.logb 2 (M : ℝ) + Real.logb 2 (1/R.μ.real R.E) + R.B n / h) := by
  have hpos (u : R.Pair) (hu : 0 < retainedLaw R.law u) :
      0 < R.μ.real (R.fiber id (R.forget u)) := by
    have he : R.fiber id (R.forget u) = R.atom u := by
      ext ω
      simp only [fiber,point,forget,atom,id_eq,Prod.mk.injEq]
    rw [he]
    exact (R.rate_pos _).mp hu
  rw [← R.event_mass,← R.cost n hi]
  refine RetainedAccounting.appendix_M1 stage R.law R.law_nonneg R.law_uniform R.event_pos
    ((Finset.card_le_univ _).trans (by simpa using hM)) W
    (fun j c => D j (R.reveal c)) ?_ ?_ (fun u => n (R.forget u)) hh
    (fun u hu => hn _ (hpos u hu)) ?_
  · intro j c hc
    exact hD j _ ((R.before_pos stage j c).mp hc)
  · intro j c z hz
    rw [R.posterior stage j c z] at hz
    exact hsupp j _ _ hz
  · intro j u hu b hb hne
    exact hsep j _ (hpos u hu) b hb hne

end Source
end Retention

end
end PaperMath.Bridge
