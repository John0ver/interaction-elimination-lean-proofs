module

public import PaperMath.Common.BridgeViewMeasure
public import PaperMath.Common.StageAverage

/-! B.48–B.52. Fresh independent responses after a realized opening. Measurability in both policy tapes. -/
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

abbrev Result (ι : Type*) := Option (PrefixTrace ι (BlockAnswer ι))
abbrev Payoff (ι : Type*) (m : ℕ) := Fin m → Word ι → Public ι → Result ι → ℝ

variable (t : A × E) (x : Word ι) (j k : ℕ) (H : Public ι) (o : List (ι × Bool))
  (f : Result ι → ℝ)

def fresh := (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j k H o).mean
    X.p (observedBits x) f

def value (w : ℕ → ι → Bool) :=
  f ((X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j k H o).evaluate (observedBits x) w)

theorem value_measurable :
    Measurable (fun z : Sample A E ι => value X z.1 x j k H o f z.2) := by
  intro T _
  exact X.P.measurable_actualTrace_test (Ω := Sample A E ι) X.measurable (fun z => z.1.1) (fun z => z.1.2)
    (by fun_prop) (by fun_prop) (X.M.mulVec x) (X.answer x) j (observedBits x)
    (fun r => f r ∈ T) k H o Prod.snd measurable_snd

theorem fresh_eq :
    fresh X t x j k H o f = ∫ w, value X t x j k H o f w ∂X.noise := by
  symm
  simpa only [realizeStream_eq_evaluate,mean,value,fresh,noise] using
    realizeStream_integral X.nonnegative X.le_one (observedBits x)
      (X.P.actualTrace t.1 (X.M.mulVec x) t.2 (X.answer x) j k H o) f

theorem fresh_measurable : Measurable (fun u => fresh X u x j k H o f) := by
  simp only [fresh_eq]
  exact ((value_measurable X x j k H o f).stronglyMeasurable.integral_prod_right'
    (ν := X.noise)).measurable

theorem fresh_bounds {M : ℝ} (hf : ∀ r, 0 ≤ f r ∧ f r ≤ M) :
    0 ≤ fresh X t x j k H o f ∧ fresh X t x j k H o f ≤ M :=
  ⟨mean_nonneg X.nonnegative X.le_one _ _ _ (fun r => (hf r).1),
    mean_le X.nonnegative X.le_one _ _ _ _ (fun _ => (hf _).2)⟩

variable (F : Payoff ι m) (l : Fin m)

def run (q : State ι) :=
  fresh X t x l.val k q.1 q.2 (F l x q.1)

/-- Re-average the state-dependent continuation under the actual
posterior. The previous observations and both tapes stay fixed. -/
def localMean (v : Point A E ι m) :=
  ∫ y, run X v.1.1 y k F v.2.1 (state X v.1 v.2.1 v.2.2) ∂law (key X v.1 v.2.1) v.2.2

theorem local_measurable : Measurable (localMean X k F) := by
  apply measurable_from_prod_countable_left
  rintro ⟨i,u⟩
  apply by_table X i
  intro r
  let q := (r u).getD (List.replicate i.val (.submitted (0,false)),[])
  refine ⟨fun z => ∑ y, FiniteConditioning.conditional prior (tableKey X i r) id
    (tableKey X i r u) y * run X z.1 y k F i q,?_,?_⟩
  · exact Finset.measurable_sum _ fun y _ => measurable_const.mul
      ((fresh_measurable X y i.val k q.1 q.2 (F i y q.1)).comp measurable_fst)
  intro z hz
  change (∫ y, run X z.1 y k F i (state X z i u) ∂law (key X z i) u) = _
  rw [integrate_law,table_key X i z r hz]
  have h : arrival X z u i.val = r u := congrFun hz u
  simp only [state,h,q]

theorem local_mono {G : Payoff ι m} (v : Point A E ι m)
    (h : ∀ y, run X v.1.1 y k F v.2.1 (state X v.1 v.2.1 v.2.2) ≤
      run X v.1.1 y k G v.2.1 (state X v.1 v.2.1 v.2.2)) :
    localMean X k F v ≤ localMean X k G v :=
  integral_mono Integrable.of_finite Integrable.of_finite h

end Opening
end ViewTest

end
end PaperMath.Bridge
