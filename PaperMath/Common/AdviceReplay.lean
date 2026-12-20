module

public import PaperMath.Common.PaidHistory
public import PaperMath.Common.AdviceUnion

/-! Expert replies are supplied by a fixed function of public history.
Such an experiment may continue through an expert's private abandonment.
Only the inclusion of actual successful paths is claimed. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open Observation
open scoped Classical
variable {ι β A E T : Type*} {b : ℕ}

def pack (b : ℕ) (L : History β) : Fin b → Bool :=
  fun i => (paidWord L)[i.val]?.getD false

def scripted (s : Fin b → Bool) (H : History β) : Bool :=
  if hi : paidLength H < b then s ⟨paidLength H,hi⟩ else false

theorem recover (L H : History β) (d : Bool)
    (h : H ++ [.paid .expert d] <+: L) (hb : paidLength L ≤ b) :
    scripted (pack b L) H = d := by
  have hp : paidWord H ++ [d] <+: paidWord L := by
    have hh := paid_prefix h
    rw [paid_append] at hh
    exact hh
  have hs := hp.length_le
  rw [List.length_append,List.length_singleton,paid_length,paid_length] at hs
  rw [scripted,dite_eq_left (by omega)]
  obtain ⟨U,hU⟩ := hp
  simp only [pack,← hU,List.append_assoc,← paid_length]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

namespace Rules
variable (P : Rules ι β T A E)

/-- The only external source of bits in this auxiliary experiment
is the chosen function g. It is fixed before the word is sampled. -/
def fixed (g : History β → Bool) : Rules ι β Unit A Unit where
  parser := P.parser
  allowed := P.allowed
  agent := P.agent
  expertBit _ _ := g
  expertAbandons _ _ _ := false

theorem reproduce (a : A) (t : T) (e : E) (u : ℕ → β) (n : ℕ)
    (H : History β) (o : List (ι × Bool)) (w : ℕ → ι → Bool) (x : ι → Bool)
    (L : History β) (v : List (ι × Bool)) (g : History β → Bool)
    (h : ∀ K, K ++ [.paid .expert (P.expertBit t e K)] <+: L → g K = P.expertBit t e K)
    (hH : completed H = 0)
    (he : (P.actualTrace a t e u 0 n H o).evaluate x w = some (.chosen (u 0) L v)) :
    ((P.fixed g).actualTrace a () () u 0 n H o).evaluate x w =
      some (.chosen (u 0) L v) := by
  induction n generalizing H o w with
  | zero => simp [actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [actualTrace] at he ⊢
    split at he
    · contradiction
    cases ha : P.agent a H o with
    | query i =>
      simp only [ha] at he
      split at he
      · rename_i hi
        rw [QueryTree.evaluate] at he
        simp only [fixed,ha,hi,Bool.false_eq_true,ite_false,ite_true,QueryTree.evaluate]
        exact ih _ _ _ hH he
      · contradiction
    | sendBit d =>
      simp only [ha] at he
      split at he
      · rename_i hi
        simp only [fixed,ha,hi,Bool.false_eq_true,ite_false,ite_true]
        exact ih _ _ _ (by rw [completed_paid,hH]) he
      · contradiction
    | takeExpertBit =>
      simp only [ha] at he
      split at he
      · rename_i hi
        have hh : completed (H ++ [.paid .expert (P.expertBit t e H)]) = 0 := by
          rw [completed_paid,hH]
        obtain ⟨tail,eq,_,_⟩ :=
          (P.actualTrace_allOutputs a t e u 0 n _ o hh.le).evaluate _ w _ he
        have hg := h H ⟨tail,eq.symm⟩
        simp only [fixed,ha,hi,hg,Bool.false_eq_true,ite_false,ite_true]
        exact ih _ _ _ hh he
      · contradiction
    | submit d =>
      simp only [ha] at he
      simp only [fixed,ha,hH,Bool.false_eq_true,ite_false,ite_true]
      exact he
    | abandon | stall => simp [ha,QueryTree.evaluate] at he

theorem fixed_replay (a : A) (t : T) (e : E) (u z : ℕ → β) (n : ℕ)
    (w : ℕ → ι → Bool) (x : ι → Bool) (L : History β) (v : List (ι × Bool))
    (g : History β → Bool)
    (h : ∀ H, H ++ [.paid .expert (P.expertBit t e H)] <+: L → g H = P.expertBit t e H)
    (he : (P.actualTrace a t e u 0 n [] []).evaluate x w = some (.chosen (u 0) L v)) :
    ((P.fixed g).actualTrace a () () z 0 n [] []).evaluate x w =
      some (.chosen (u 0) L v) := by
  rw [(P.fixed g).before_feedback a () () z u 0 n [] [] (by simp [completed]) (by omega)]
  exact P.reproduce a t e u n [] [] w x L v g h rfl he

end Rules
end
end PaperMath.Transcript.Protocol
