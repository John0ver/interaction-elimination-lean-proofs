module

public import PaperMath.Common.BridgeDualRules

/-! B.37. On the prescribed public prefix, simultaneous simulation and replay of the first expert give exactly the same selected observations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Dual

variable {ι β T A E : Type*} (P : Rules ι β T A E)

theorem must_prefix (a : A) (t : T) (e : E) (u : ℕ → β) (j n : ℕ)
    (H : History β) (o : Reads ι) (x : ι → Bool) (w : Noise ι)
    {b : β} {π : History β} {r : Reads ι} (hH : completed H ≤ j)
    (he : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen b π r)) :
    H <+: π := by
  obtain ⟨L,hL,_,_⟩ := (P.actualTrace_allOutputs a t e u j n H o hH).evaluate
    x w (.chosen b π r) he
  exact ⟨L,hL.symm⟩

variable (t v : T) (e : E)

theorem agree (a : A) (d : T) (f : E) (u : ℕ → β) (j n : ℕ)
    (H : History β) (o : Reads ι) (x : ι → Bool) (w : Noise ι)
    (b : β) (π : History β) (r : Reads ι) (hH : completed H ≤ j) (hs : safe P t v e π) :
    ((pair P t v e).actualTrace a d f u j n H o).evaluate x w = some (.chosen b π r) ↔
      ((shadow P (P.expertBit t e)).actualTrace a () () u j n H o).evaluate x w =
        some (.chosen b π r) := by
  induction n generalizing H o w with
  | zero => rfl
  | succ n ih =>
    by_cases hp : H <+: π
    case neg =>
      exact iff_of_false (fun hh => hp (must_prefix _ _ _ _ _ _ _ _ _ _ _ hH hh))
        (fun hh => hp (must_prefix _ _ _ _ _ _ _ _ _ _ _ hH hh))
    obtain ⟨ht,hv⟩ := active_prefix P t v e π hs H hp
    rw [Rules.actualTrace,Rules.actualTrace]
    have he : (pair P t v e).expertAbandons d f H = false := by simp [pair,ht,hv]
    simp only [he,show (shadow P (P.expertBit t e)).expertAbandons () () H = false from rfl,
      Bool.false_eq_true,↓reduceIte,
      show (pair P t v e).agent a H o = check P t v e H (P.agent a H o) from rfl,
      show (shadow P (P.expertBit t e)).agent = P.agent from rfl,
      show (pair P t v e).allowed = P.allowed from rfl,
      show (shadow P (P.expertBit t e)).allowed = P.allowed from rfl,
      show (pair P t v e).parser = P.parser from rfl,
      show (shadow P (P.expertBit t e)).parser = P.parser from rfl,
      show (pair P t v e).expertBit d f = P.expertBit t e from rfl,
      show (shadow P (P.expertBit t e)).expertBit () () = P.expertBit t e from rfl]
    cases ha : P.agent a H o with
    | query i =>
      simp only [check]
      split
      · rw [QueryTree.evaluate,QueryTree.evaluate]
        exact ih _ _ _ hH
      · rfl
    | sendBit c =>
      simp only [check]
      split
      · exact ih _ _ _ (by rwa [completed_paid])
      · rfl
    | submit c =>
      simp only [check]
      split
      · rfl
      · split
        · exact ih _ _ _ (by rw [completed_submitted]; omega)
        · rfl
    | takeExpertBit =>
      by_cases h : P.expertBit t e H = P.expertBit v e H
      · simp only [check,ite_eq_left h]
        split
        · exact ih _ _ _ (by rwa [completed_paid])
        · rfl
      · simp only [check,ite_eq_right h]
        split
        · refine iff_of_false (by simp [QueryTree.evaluate]) ?_
          intro hh
          have hl : completed (H ++ [.paid .expert (P.expertBit t e H)]) ≤ j := by
            rwa [completed_paid]
          obtain ⟨L,hL⟩ := must_prefix _ _ _ _ _ _ _ _ _ _ _ hl hh
          exact h ((compatible_follows P v e π hs.2.2.1 H _ L (by simpa using hL.symm)).symm)
        · rfl
    | abandon | stall => rfl

end Dual

end
end PaperMath.Bridge
