module

public import PaperMath.Common.BridgeScriptVirtual

/-! B.13–B.15. Retain every paid event and queried response up to a stage under compatible scripted replies. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} (P : Rules ι β T A E)

theorem imitate (a : A) (t : T) (e : E) (u v : ℕ → β) (j n : ℕ)
    (H : History β) (o : List (ι × Bool)) (w : ℕ → ι → Bool) (x : ι → Bool)
    (b : β) (π : History β) (r : List (ι × Bool)) (g : History β → Bool)
    (hH : completed H ≤ j) (hprev : ∀ k, k < j → u k = v k) (hg : follows g π)
    (he : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen b π r)) :
    ((shadow P g).actualTrace a () () v j n H o).evaluate x w = some (.chosen b π r) := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [Rules.actualTrace] at he ⊢
    split at he
    · contradiction
    simp only [show (shadow P g).expertAbandons () () H = false from rfl,
      Bool.false_eq_true,↓reduceIte,show (shadow P g).agent = P.agent from rfl,
      show (shadow P g).parser = P.parser from rfl,show (shadow P g).allowed = P.allowed from rfl]
    cases ha : P.agent a H o with
    | query i =>
      simp only [ha] at he
      dsimp only
      split at he
      · rename_i hi
        rw [ite_eq_left hi,QueryTree.evaluate]
        rw [QueryTree.evaluate] at he
        exact ih _ _ _ hH he
      · contradiction
    | sendBit c =>
      simp only [ha] at he
      dsimp only
      split at he
      · rename_i hi
        rw [ite_eq_left hi]
        exact ih _ _ _ (by rw [completed_paid]; exact hH) he
      · contradiction
    | takeExpertBit =>
      simp only [ha] at he
      dsimp only
      split at he
      · rename_i hi
        have hh : completed (H ++ [.paid .expert (P.expertBit t e H)]) ≤ j := by
          rw [completed_paid]; exact hH
        obtain ⟨tail,hπ,_,_⟩ :=
          (P.actualTrace_allOutputs a t e u j n _ o hh).evaluate x w (.chosen b π r) he
        have hb : (shadow P g).expertBit () () H = P.expertBit t e H :=
          hg H _ tail (by simpa using hπ)
        rw [ite_eq_left hi,hb]
        exact ih _ _ _ hh he
      · contradiction
    | submit c =>
      simp only [ha] at he
      dsimp only
      split at he
      · rename_i hi
        rw [ite_eq_left hi]
        exact he
      · rename_i hi
        have hlt := lt_of_le_of_ne hH hi
        rw [ite_eq_right hi,← hprev _ hlt]
        split at he
        · rename_i hc
          rw [ite_eq_left hc]
          exact ih _ _ _ (by rw [completed_submitted]; omega) he
        · contradiction
    | abandon | stall => simp [ha,QueryTree.evaluate] at he

theorem no_abandonment (a : A) (t : T) (e : E) (u : ℕ → β) (j n : ℕ)
    (w : ℕ → ι → Bool) (x : ι → Bool) (b : β) (π : History β) (r : List (ι × Bool))
    (he : P.finiteTrace a t e u j n w x = some (.chosen b π r)) :
    (shadow P (P.expertBit t e)).finiteTrace a () () u j n w x = some (.chosen b π r) := by
  have hh : completed ([] : History β) ≤ j := by simp [completed]
  obtain ⟨tail,hπ,_,hc⟩ :=
    (P.actualTrace_allOutputs a t e u j n [] [] hh).evaluate x w (.chosen b π r) he
  rw [List.nil_append] at hπ
  subst tail
  exact imitate P a t e u u j n [] [] w x b π r _ hh (fun _ _ => rfl)
    (compatible_follows P t e π hc) he

end ScriptLaw

end
end PaperMath.Bridge
