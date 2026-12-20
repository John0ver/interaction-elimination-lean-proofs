module

public import PaperMath.Common.SignedMeans

/-! B.6, grouping at the start of a stage. Each group is determined by
the earlier roots and the prescribed bits on the preceding public history.
Private abandonment may remove paths. The comparison will charge them as
failures and never add their counterfactual observations to the fee. -/
@[expose] public section
namespace PaperMath
noncomputable section
open Transcript.Protocol
open scoped Classical

theorem Transcript.Protocol.Rules.compatible_append {ι β T A E : Type*}
    (P : Rules ι β T A E) (t : T) (e : E) (H L R : History β) :
    P.Compatible t e H (L ++ R) ↔ P.Compatible t e H L ∧ P.Compatible t e (H ++ L) R := by
  induction L generalizing H with
  | nil => simp [Rules.Compatible]
  | cons a L ih =>
    have he : H ++ a::L = (H ++ [a]) ++ L := (List.append_assoc H [a] L).symm
    rw [he]
    cases a with
    | submitted b => exact ih _
    | paid who b =>
      cases who with
      | agent => exact ih _
      | expert =>
        simp only [List.cons_append,Rules.Compatible,and_assoc]
        exact and_congr_right fun _ => ih _

namespace Observation.Experiment
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

abbrev Public (ι : Type*) := History (BlockAnswer ι)

def earlier (j : Fin m) (x : ι → ZMod 2) : ι → ZMod 2 :=
  fun i => if (X.stage i).val < j.val then x i else 0

theorem earlier_eq (j : Fin m) (x y : ι → ZMod 2) (h : X.earlier j x = X.earlier j y)
    (i : ι) (hi : (X.stage i).val < j.val) : x i = y i := by
  simpa only [earlier,hi,ite_true] using congrFun h i

def peers (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) : Finset (ι → ZMod 2) :=
  Finset.univ.filter (fun y => X.earlier j y = v ∧ X.P.Compatible (X.M.mulVec y) e [] H)

theorem mem_peers (e : E) (j : Fin m) (v y : ι → ZMod 2) (H : Public ι) :
    y ∈ X.peers e j v H ↔ X.earlier j y = v ∧ X.P.Compatible (X.M.mulVec y) e [] H := by
  simp [peers]

theorem peers_start (e : E) (j : Fin m) (v : ι → ZMod 2) :
    X.peers e j v [] = Finset.univ.filter (fun y => X.earlier j y = v) := by
  ext y
  simp [peers,Rules.Compatible]

theorem peers_agent (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (b : Bool) :
    X.peers e j v (H ++ [.paid .agent b]) = X.peers e j v H := by
  ext y
  simp [mem_peers,Rules.compatible_append,Rules.Compatible]

theorem peers_submit (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (a : BlockAnswer ι) :
    X.peers e j v (H ++ [.submitted a]) = X.peers e j v H := by
  ext y
  simp [mem_peers,Rules.compatible_append,Rules.Compatible]

theorem peers_expert (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (b : Bool) :
    X.peers e j v (H ++ [.paid .expert b]) = (X.peers e j v H).filter
      (fun y => X.P.expertBit (X.M.mulVec y) e H = b) := by
  ext y
  simp [mem_peers,Rules.compatible_append,Rules.Compatible,and_assoc]

/-- A block answer is charged as a minority if it has at most half of
the compatible inputs. Ties are charged on both sides. -/
def minority (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (b : BlockAnswer ι) : Prop :=
  (X.peers e j v H).card ≤ 2 * ((X.peers e j v H).filter
    (fun y => b ≠ X.answer y j.val)).card

/-- The public history just before a submission has no bit since the last
marker precisely when it has no proper prefix with the same marker count. -/
def opening {β : Type*} (j : ℕ) (H : History β) : Prop :=
  completed H = j ∧ ∀ L, L <+: H → completed L = j → L = H

def test (e : E) (j : Fin m) (x : ι → ZMod 2) (H : Public ι) : Prop :=
  opening j.val H ∧ X.minority e j (X.earlier j x) H (X.answer x j.val)

def blockMask (j : Fin m) (i : ι) : Bool := decide ((X.stage i).val = j.val)

theorem blockMask_covers (j : Fin m) (x y : ι → ZMod 2) (he : X.earlier j x = X.earlier j y) :
    X.P.Covers j.val (observedBits x) (observedBits y) (X.blockMask j) := by
  intro H i hH hi hne
  have hs : (X.stage i).val = completed H := X.localQueries H i hi
  have ht : (X.stage i).val = j.val := by
    by_contra h
    exact hne ((observedBits_eq_iff x y i).mpr (X.earlier_eq j x y he i (by omega)))
  exact decide_eq_true ht

theorem blockMask_ends (j : Fin m) : X.P.EndsAt j.val (X.blockMask j) := by
  intro H i hH hi
  have hs : (X.stage i).val = completed H := X.localQueries H i hi
  exact decide_eq_false (by omega : ¬(X.stage i).val = j.val)

end Observation.Experiment
end
end PaperMath
