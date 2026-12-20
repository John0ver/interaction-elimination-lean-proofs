module

public import PaperMath.Common.BridgeAttach
public import PaperMath.Common.BridgeModel

/-! Staged composition. The reported field vector is zero outside the current block. A correct submission updates precisely the known prefix. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

def tail (v : Fin m → ℝ) (j : ℕ) := ∑ i : Fin m, if j ≤ i.val then v i else 0

theorem tail_zero (v : Fin m → ℝ) : tail v 0 = ∑ i, v i := by simp [tail]

theorem tail_next (v : Fin m → ℝ) (j : Fin m) : tail v j.val = v j + tail v (j.val+1) := by
  have he (i : Fin m) : (if j.val ≤ i.val then v i else 0) =
      (if j = i then v j else 0) + (if j.val+1 ≤ i.val then v i else 0) := by
    by_cases h : j = i
    · subst i; simp
    · have hh : j.val ≠ i.val := fun e => h (Fin.ext e)
      rw [ite_eq_right h,zero_add]
      split_ifs <;> first | rfl | omega
  simp only [tail,he,Finset.sum_add_distrib]
  simp

theorem tail_end (v : Fin m → ℝ) {j : ℕ} (h : m ≤ j) : tail v j = 0 := by
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem tail_nonneg {v : Fin m → ℝ} (h : ∀ j, 0 ≤ v j) (n : ℕ) : 0 ≤ tail v n :=
  Finset.sum_nonneg fun j _ => by split; exact h j; exact le_rfl

abbrev Word (W : Workflow ι ρ m) (j : Fin m) := Block W.stage j → ZMod 2
abbrev Frame (W : Workflow ι ρ m) := ∀ j : Fin m, (ι → ZMod 2) →
    Program (Block W.stage j) (Word W j)
abbrev Flow (ι : Type*) := Mix (Script ι (BlockAnswer ι))

def say (W : Workflow ι ρ m) (b : Bool) (j : Fin m) (z : Word W j) : BlockAnswer ι :=
  (update W.stage j 0 z,b)

theorem say_iff (W : Workflow ι ρ m) (b : Bool) (j : Fin m) (z : Word W j) (x : ι → ZMod 2) :
    say W b j z = blockAnswer W.stage b x j.val ↔ z = currentRestriction W.stage j.val x := by
  constructor
  · intro h
    funext i
    have ht := congrFun (congrArg Prod.fst h) i.val
    simpa [say,blockAnswer,update,i.property,currentRestriction] using ht
  · rintro rfl
    apply Prod.ext _ rfl
    funext i
    by_cases h : (W.stage i).val = j.val <;>
      simp [say,update,h,currentRestriction]

def Legal (W : Workflow ι ρ m) (j : Fin m) (Q : Flow ι) : Prop :=
  Q.Every fun q => q.Valid (fun i => (W.stage i).val) (m-1) j.val

def loc (W : Workflow ι ρ m) (j : Fin m) := fun i : Block W.stage j => i.val

def chain (W : Workflow ι ρ m) (P : Frame W) (b : Bool) (j : Fin m) (y : ι → ZMod 2) :
    Flow ι :=
  (P j y).liftStage (loc W j) fun z =>
    if h : j.val+1 < m then
      (chain W P b ⟨j.val+1,h⟩ (update W.stage j y z)).map (.step (say W b j z) ·)
    else Mix.fixed (.last (say W b j z))
termination_by m - j.val

theorem chain_legal (W : Workflow ι ρ m) (P : Frame W) (b : Bool) (j : Fin m)
    (y : ι → ZMod 2) : Legal W j (chain W P b j y) := by
  rw [chain]
  apply Program.stage_valid _ _ _ _ _ _ (fun i => i.property)
  intro z
  split
  · rename_i h
    intro i
    exact ⟨by omega,chain_legal W P b ⟨j.val+1,h⟩ (update W.stage j y z) i⟩
  · intro i
    change j.val = m-1
    omega
termination_by m - j.val

end
end PaperMath.Bridge
