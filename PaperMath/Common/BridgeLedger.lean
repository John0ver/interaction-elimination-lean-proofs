module

public import PaperMath.Common.BridgeStrategy
public import PaperMath.Common.BridgeIntegral

/-! The fee on the original product measure equals the finite expectation including all failed paths. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

namespace Strategy
variable [Fintype M] (P : Strategy W M)

def C (b : Bool) : (P.X b).Ledger where
  reads x z := (P.result b x z).1
  paid _ _ := P.width
  measurable_count x i :=
    measurable_run (observedBits x)
      (fun a => ((P.lesson b).plan a ((P.lesson b).send (W.M.mulVec x))).track
        ((P.X b).answer x) 0 [])
      (fun v => countAt i (v.getD ([],false)).1)
  measurable_paid _ := measurable_const
  records x := Filter.Eventually.of_forall fun z j hj _ _ _ he => by
    have h := (P.lesson b).records z.1.1 (W.M.mulVec x) (j := j) hj
      (truth := (P.X b).answer x) (x := observedBits x) (w := z.2) he
    exact ⟨h.1,fun hlast => ⟨(h.2.2 hlast).1,h.2.1⟩⟩

omit [Fintype M] in
theorem total_calls (r : Reads ι) : ∑ i, countAt i r = r.length := by
  simpa [tally] using (tally_eq_sum (fun _ => true) r).symm

def price (width : ℕ) (γ w : ℝ) (_ : Bool) (n : ℕ) := γ * width + w * n
def failure (b : Bool) (_ : ℕ) : ℝ := if b then 0 else 1

def fees : Profile ι := fun x b => P.avg b x (price P.width W.γ W.w)

theorem path_fee (b : Bool) (x : ι → ZMod 2) (z : Sample P.Seed Unit ι) :
    (P.C b).fee W.w W.γ x z =
    price P.width W.γ W.w (P.result b x z).2 (P.result b x z).1.length := by
  change W.γ * P.width + W.w * (∑ i, (countAt i (P.result b x z).1 : ℝ)) = _
  rw [← Nat.cast_sum,total_calls]
  rfl

theorem integrable (b : Bool) (x : ι → ZMod 2) :
    Integrable ((P.C b).fee W.w W.γ x) (P.X b).μ := by
  simp_rw [show (P.C b).fee W.w W.γ x =
      fun z => price P.width W.γ W.w (P.result b x z).2 (P.result b x z).1.length
      from funext (P.path_fee b x)]
  exact integrable_run _ (observedBits x)
    (fun a => ((P.lesson b).plan a ((P.lesson b).send (W.M.mulVec x))).track
      ((P.X b).answer x) 0 []) (Script.payoff (price P.width W.γ W.w))

theorem expectation (b : Bool) (x : ι → ZMod 2) (f : Bool → ℕ → ℝ) :
    (∫ z, f (P.result b x z).2 (P.result b x z).1.length ∂(P.X b).μ) = P.avg b x f := by
  refine ((P.lesson b).outcome_avg P.μA (P.X b).nonnegative (P.X b).le_one
    (W.M.mulVec x) ((P.X b).answer x) (observedBits x) f).trans ?_
  rw [μA,FiniteProductLaw.integral_atomMeasure]
  change P.seeds.avg (fun u =>
    (u (b,P.parse (P.write (P.encode (W.M.mulVec x))))).avg W.p (observedBits x)
      (blockAnswer W.stage b x) 0 f) = _
  rw [P.recover]
  exact Mix.marginal (fun t : Bool × M => P.act t.1 t.2) (b,P.encode (W.M.mulVec x))
    (fun q => q.avg W.p (observedBits x) (blockAnswer W.stage b x) 0 f)

theorem actual_fee (b : Bool) (x : ι → ZMod 2) :
    (∫ z, (P.C b).fee W.w W.γ x z ∂(P.X b).μ) = P.fees x b := by
  simp_rw [P.path_fee]
  exact P.expectation b x _

theorem actual_risk (b : Bool) (x : ι → ZMod 2) :
    (P.X b).μ.real ((P.X b).G x (m-1))ᶜ = P.avg b x failure := by
  rw [← integral_indicator_one ((P.X b).measurable_G x (m-1)).compl,
    ← P.expectation b x failure]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp [Set.indicator, P.event, failure]
  cases (P.result b x z).2 <;> simp

end Strategy

end
end PaperMath.Bridge
