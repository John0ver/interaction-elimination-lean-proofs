module

public import PaperMath.Common.BridgeBeforeStop
public import PaperMath.Common.BridgePath

/-! B.2. Every terminating execution in either world induces a finite stopped record. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace Before

variable {ι β T A E : Type*} (P : Rules ι β T A E)

variable (t v d : T) (a : A) (e : E) (u : ℕ → β)
  (x : ι → Bool) (w : Noise ι) (last n : ℕ) (o : Reads ι)
  {H : History β} {l : Reads ι}

theorem bounded_stop (ht : P.expertAbandons t e [] = false)
    (hv : P.expertAbandons v e [] = false) (hd : P.expertAbandons d e [] = false)
    (hs : Path.stop x P a d e u last n [] o w = some (H,l)) :
    ∃ b r, ((first P t v).actualTrace (a,e) () () (fun _ => none) 0 n [] o).evaluate x w =
        some (.chosen b [] r) := by
  induction n generalizing o w with
  | zero => contradiction
  | succ n ih =>
    rw [Path.stop,ite_eq_right (by simp [hd])] at hs
    rw [Rules.actualTrace]
    have ha : (first P t v).agent (a,e) [] o = cut (P.agent a [] o) := by
      simp [first,decision,ht,hv]
    simp only [show (first P t v).expertAbandons () () [] = false from rfl,
      Bool.false_eq_true,↓reduceIte,ha,
      show (first P t v).allowed [] = P.allowed [] from rfl]
    cases h : P.agent a [] o with
    | query i =>
      simp only [h] at hs
      simp only [cut]
      split at hs
      · rename_i hi
        rw [ite_eq_left hi,QueryTree.evaluate]
        exact ih _ _ hs
      · contradiction
    | stall => simp [h] at hs
    | submit c | abandon | sendBit c | takeExpertBit => simp [cut,completed,QueryTree.evaluate]

theorem retained (hd : d = t ∨ d = v)
    (hs : Path.stop x P a d e u last n [] [] w = some (H,l)) :
    ((a,e),w) ∈ alive (first P t v) (fun _ => none) 0 [] x := by
  change reach P t v x ((a,e),w) ≠ none
  by_cases h : P.expertAbandons t e [] = true ∨ P.expertAbandons v e [] = true
  · rw [immediate _ _ _ _ _ h]; simp
  simp only [not_or,Bool.not_eq_true] at h
  have h' : P.expertAbandons d e [] = false := hd.elim (fun he => he.symm ▸ h.1)
    (fun he => he.symm ▸ h.2)
  obtain ⟨b,r,hr⟩ := bounded_stop P t v d a e u x w last n [] h.1 h.2 h' hs
  rw [(reach_iff P t v x ((a,e),w) b r).mpr ⟨n,hr⟩]
  simp

end Before

end
end PaperMath.Bridge
