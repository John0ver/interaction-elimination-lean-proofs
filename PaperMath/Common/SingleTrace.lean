module

public import PaperMath.Common.LeafSuccess

/-! A complete one-block answer identifies one world. A stopping
cutoff is imposed on the observed list, whose length is the actual
number of queries on this leaf. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open Advice Observation
open scoped Classical
variable {ι β A E T : Type*}

def accept (keep : History β → Prop) (t : ℕ) (b : β) :
    Option (PrefixTrace ι β) → ℝ
  | some (.chosen v H o) => if v = b ∧ keep H ∧ o.length ≤ t then 1 else 0
  | _ => 0

theorem accept_spec {keep : History β → Prop} {t : ℕ} {b : β}
    {v : Option (PrefixTrace ι β)} (h : accept keep t b v ≠ 0) :
    ∃ H o, v = some (.chosen b H o) ∧ keep H ∧ o.length ≤ t := by
  cases v with
  | none => contradiction
  | some v =>
    cases v with
    | pending => contradiction
    | chosen y H o =>
      simp only [accept] at h
      split at h
      · rename_i he
        rw [he.1]
        exact ⟨_,_,rfl,he.2⟩
      · contradiction

theorem accept_bounds (keep : History β → Prop) (t : ℕ) (b : β)
    (v : Option (PrefixTrace ι β)) : 0 ≤ accept keep t b v ∧ |accept keep t b v| ≤ 1 := by
  cases v with
  | none => simp [accept]
  | some v =>
    cases v with
    | pending => norm_num [accept]
    | chosen _ _ _ => simp only [accept]; split <;> norm_num

def Aligned (k : ℕ) (Q : QueryTree ι (PrefixTrace ι β)) : Prop :=
  ∀ r v H o, Q.answer r = some (.chosen v H o) → o.length = k + Q.calls r

theorem Rules.aligned (P : Rules ι β T A E) (a : A) (d : T) (e : E) (u : ℕ → β)
    (j n : ℕ) (H : History β) (o : List (ι × Bool)) :
    Aligned o.length (P.actualTrace a d e u j n H o) := by
  induction n generalizing H o with
  | zero => simp [actualTrace,Aligned,QueryTree.answer]
  | succ n ih =>
    rw [actualTrace]
    split
    · simp [Aligned,QueryTree.answer]
    cases P.agent a H o with
    | query i =>
      dsimp only
      split
      · intro r v L l he
        have h := ih H (o ++ [(i,r.1)]) r.2 v L l he
        simp only [List.length_append,List.length_singleton] at h
        rw [QueryTree.calls,h,add_assoc]
      · simp [Aligned,QueryTree.answer]
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _
      · simp [Aligned,QueryTree.answer]
    | submit b =>
      dsimp only
      split
      · simp [Aligned,QueryTree.answer,QueryTree.calls]
      split
      · exact ih _ _
      · simp [Aligned,QueryTree.answer]
    | abandon | stall => simp [Aligned,QueryTree.answer]

theorem accept_unique {stage : ι → Fin 1} {u : Bool} {keep : History (BlockAnswer ι) → Prop}
    {t : ℕ} (v : Option (PrefixTrace ι (BlockAnswer ι))) (x y : ι → ZMod 2)
    (hx : accept keep t (blockAnswer stage u x 0) v ≠ 0)
    (hy : accept keep t (blockAnswer stage u y 0) v ≠ 0) : x = y := by
  obtain ⟨_,_,ex,_⟩ := accept_spec hx
  obtain ⟨_,_,ey,_⟩ := accept_spec hy
  have ht := (PrefixTrace.chosen.inj (Option.some.inj (ex.symm.trans ey))).1
  funext i
  have h : (stage i).val = 0 := by have := (stage i).isLt; omega
  simpa [blockAnswer,h] using congrFun (congrArg Prod.fst ht) i

theorem Rules.single_tree [Fintype ι] (P : Rules ι (BlockAnswer ι) T A E)
    (a : A) (d : T) (e : E) (z : ℕ → BlockAnswer ι) (n t : ℕ)
    (stage : ι → Fin 1) (u : Bool) (keep : History (BlockAnswer ι) → Prop)
    (hr : 0 < (Fintype.card ι:ℝ)) {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i)
    (hp' : ∀ i, p i ≤ 3/8) :
    (∑ x, (P.actualTrace a d e z 0 n [] []).mean p (observedBits x)
      (accept keep t (blockAnswer stage u x 0))) ≤
      envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2) := by
  apply QueryTree.tree_success hp hp' _ hr _ _ accept_unique
  · intro r x hx
    obtain ⟨H,o,he,_,ht⟩ := accept_spec hx
    rw [P.aligned a d e z 0 n [] [] r _ _ _ he,List.length_nil,zero_add] at ht
    exact ht
  · exact fun _ v => (le_abs_self _).trans (accept_bounds keep t _ v).2

end
end PaperMath.Transcript.Protocol
