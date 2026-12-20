module

public import PaperMath.Common.BridgeEvidenceHistory

/-! Changing the alphabet of submitted answers commutes with the trace and with stopping on wrong answers and private abandonment. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι β T A E : Type*}

namespace Coordinates

variable (e : β ≃ β)

def trace : PrefixTrace ι β → PrefixTrace ι β
  | .pending => .pending
  | .chosen b H r => .chosen (e b) (hist e H) r

theorem trace_back (p : PrefixTrace ι β) : trace e.symm (trace e p) = p := by
  cases p <;> simp [trace,past]

variable (P : Rules ι β T A E) (a : A) (t : T) (v : E) (u : ℕ → β)

theorem tree (j n : ℕ) (H : History β) (r : Reads ι) :
    (rules e P).actualTrace a t v (e ∘ u) j n (hist e H) r =
    (P.actualTrace a t v u j n H r).mapOutput (trace e) := by
  induction n generalizing H r with
  | zero => rfl
  | succ n ih =>
    rw [Rules.actualTrace,Rules.actualTrace]
    have h1 : (rules e P).expertAbandons t v (hist e H) = P.expertAbandons t v H := by
      simp only [rules,past]
    have h2 : (rules e P).expertBit t v (hist e H) = P.expertBit t v H := by
      simp only [rules,past]
    have h3 : (rules e P).parser (hist e H) = P.parser H := by simp only [rules,past]
    have h4 : (rules e P).allowed (hist e H) = P.allowed H := by simp only [rules,past]
    have h5 : (rules e P).agent a (hist e H) r = move e (P.agent a H r) := by
      simp only [rules,past]
    simp only [h1,h2,h3,h4,h5]
    by_cases hv : P.expertAbandons t v H = true
    · simp [hv,QueryTree.mapOutput]
    rw [ite_eq_right hv,ite_eq_right hv]
    cases ha : P.agent a H r <;>
      simp only [move,count,Function.comp_apply,e.injective.eq_iff,
        ← history_paid,← history_submitted,ih] <;>
      first | rfl | (split_ifs <;> rfl)

theorem finished (x : ι → Bool) (j n : ℕ) (H : History β) (r : Reads ι) (w : Noise ι) :
    Path.stop x (rules e P) a t v (e ∘ u) j n (hist e H) r w =
    (Path.stop x P a t v u j n H r w).map (Prod.map (hist e) id) := by
  induction n generalizing H r w with
  | zero => rfl
  | succ n ih =>
    rw [Path.stop,Path.stop]
    have h1 : (rules e P).expertAbandons t v (hist e H) = P.expertAbandons t v H := by
      simp only [rules,past]
    have h2 : (rules e P).expertBit t v (hist e H) = P.expertBit t v H := by
      simp only [rules,past]
    have h3 : (rules e P).parser (hist e H) = P.parser H := by simp only [rules,past]
    have h4 : (rules e P).allowed (hist e H) = P.allowed H := by simp only [rules,past]
    have h5 : (rules e P).agent a (hist e H) r = move e (P.agent a H r) := by
      simp only [rules,past]
    simp only [h1,h2,h3,h4,h5]
    by_cases hv : P.expertAbandons t v H = true
    · simp [hv]
    rw [ite_eq_right hv,ite_eq_right hv]
    cases ha : P.agent a H r <;>
      simp only [move,count,Function.comp_apply,ne_eq,e.injective.eq_iff,
        ← history_paid,← history_submitted,ih] <;>
      first | rfl | (split_ifs <;> rfl)

theorem finite (j n : ℕ) (w : Noise ι) (x : ι → Bool) :
    (rules e P).finiteTrace a t v (e ∘ u) j n w x =
    (P.finiteTrace a t v u j n w x).map (trace e) := by
  unfold Rules.finiteTrace
  rw [show ([] : History β) = hist e [] from rfl]
  exact (congrArg (fun Q : QueryTree ι (PrefixTrace ι β) => Q.evaluate x w)
    (tree e P a t v u j n [] [])).trans (QueryTree.evaluate_mapOutput _ _ _ _)

end Coordinates

end
end PaperMath.Bridge
