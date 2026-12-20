module

public import PaperMath.Common.BridgeLabelStop

/-! E.2. The observations up to common stopping form an initial segment of either successful path. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels



variable {ι β T A E : Type*} (P : Rules ι β T A E)
  (a : A) (t : T) (e : E) (u : ℕ → β)
  (j n : ℕ) (H : History β) (o : Reads ι) (x : ι → Bool) (w : Noise ι)
  {b : β} {K : History β} {r : Reads ι}

theorem initial_segment
    (he : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen b K r)) :
    o <+: r := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [Rules.actualTrace] at he
    split at he
    · contradiction
    cases h : P.agent a H o with
    | query i =>
      simp only [h] at he
      split at he
      · rw [QueryTree.evaluate] at he
        exact (List.prefix_append _ _).trans (ih _ _ _ he)
      · contradiction
    | sendBit c | takeExpertBit =>
      simp only [h] at he
      split at he
      · exact ih _ _ _ he
      · contradiction
    | submit c =>
      simp only [h] at he
      split at he
      · rw [QueryTree.evaluate] at he
        cases he
        exact List.prefix_refl _
      · split at he
        · exact ih _ _ _ he
        · contradiction
    | abandon | stall => simp [h,QueryTree.evaluate] at he

/-- Along a correct prefix the paired stopping time either sees the
other party abandon earlier or sees the same correct answer. -/
theorem success_prefix (v : T)
    (he : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen b K r)) :
    ∃ L s, Path.stop x (both P t v) a t e u j n H o w = some (L,s) ∧
      s <+: r ∧ P.expertAbandons t e L = false ∧
      (P.expertAbandons v e L = true ∨ P.agent a L s = .submit b) := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    have hpre := initial_segment P a t e u j (n+1) H o x w he
    rw [Rules.actualTrace] at he
    split at he
    · contradiction
    rename_i hh
    have ha : P.expertAbandons t e H = false := Bool.eq_false_iff.mpr hh
    rw [Path.stop]
    cases hv : P.expertAbandons v e H with
    | true =>
      exact ⟨H,o,by simp [both,hv],hpre,ha,Or.inl hv⟩
    | false =>
      simp only [both,ha,hv,Bool.or_false,Bool.false_eq_true,ite_false]
      cases h : P.agent a H o with
      | query i =>
        simp only [h] at he
        dsimp only
        split at he
        · rename_i hi
          erw [ite_eq_left hi]
          rw [QueryTree.evaluate] at he
          exact ih _ _ _ he
        · contradiction
      | sendBit c | takeExpertBit =>
        simp only [h] at he
        dsimp only
        split at he
        · rename_i hi
          erw [ite_eq_left hi]
          exact ih _ _ _ he
        · contradiction
      | submit c =>
        simp only [h] at he
        dsimp only
        split at he
        · rename_i hj
          rw [QueryTree.evaluate] at he
          cases he
          rw [ite_eq_left (Or.inl hj)]
          exact ⟨_,_,rfl,List.prefix_refl _,ha,Or.inr h⟩
        · rename_i nh
          split at he
          · rename_i hv'
            rw [ite_eq_right (by simp [nh,hv'])]
            exact ih _ _ _ he
          · contradiction
      | abandon | stall => simp [h,QueryTree.evaluate] at he

end EqualLabels

end
end PaperMath.Bridge
