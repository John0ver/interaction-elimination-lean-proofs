module

public import PaperMath.Common.BridgeReportMarginal

/-! H.5. The information supremum and the finite measurable decoding partition. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {U : Type*} [Fintype U] (S : Statistic A m U)

/-- Information in a finite statistic of the original record, in bits. -/
def rate := Acquisition.information (mix X S) Prod.snd (message X S)

/-- Mutual information with the finite input, defined by all finite
measurable observations of the agent tape, failure stage and full word.
The law of the tape itself need not be discrete. -/
def rates : Set ℝ := {r | ∃ n, ∃ T : Statistic A m (Fin n), rate X T = r}

def info := sSup (rates X)

theorem rate_ceiling :
    rate X S ≤ finiteEntropy (prior (ι := ι)) / Real.log 2 := by
  rw [rate,Acquisition.information,mix_prior]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact sub_le_self _ (Finset.sum_nonneg fun u _ =>
    mul_nonneg (marginal_nonneg (mix_nn X S) _ _)
      (conditional_entropy_nonneg (mix_nn X S) _ _ _))

theorem rates_bounded : BddAbove (rates X) := by
  refine ⟨finiteEntropy (prior (ι := ι)) / Real.log 2,?_⟩
  rintro r ⟨n,T,rfl⟩
  exact rate_ceiling X T

def recode {V : Type*} (e : U ≃ V) : Statistic A m V where
  read a j B := e (S.read a j B)
  fibers j B v := by
    simp only [← Equiv.eq_symm_apply]
    exact S.fibers j B _

abbrev index (ι : Type*) [Fintype ι] := Fintype.equivFin (Option (Word ι))

def witness := recode (estimate X) (index ι)

theorem witness_mem : rate X (witness X) ∈ rates X :=
  ⟨_,witness X,rfl⟩

theorem witness_eq (hm : 1 ≤ m) (y : Atom X (witness X)) :
    (index ι).symm (message X (witness X) y) =
      if event X (witness X) y = none then some y.2 else none := by
  rcases y with ⟨⟨_,z,rfl⟩,x⟩
  change (index ι).symm ((index ι) (observe X (estimate X) x z)) =
    if flag X x z = none then some x else none
  rw [Equiv.symm_apply_apply,estimate_eq X hm]

end Report

end
end PaperMath.Bridge
