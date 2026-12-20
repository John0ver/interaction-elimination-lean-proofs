module

public import PaperMath.Common.BridgeTeaching
public import PaperMath.Common.BridgeCount

/-! From deterministic local bounds to the number of observations in the actual ledger for every tape and every noise sequence. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

def Strategy.Uniform (P : Strategy W M) (u : ℝ) : Prop :=
  ∀ b t, (P.act b t).Every (fun q => q.observations ≤ u)

def Strategy.Capped [Fintype M] (P : Strategy W M) (u : ℝ) : Prop :=
  ∀ b x z, (((P.C b).reads x z).length : ℝ) ≤ u

theorem Strategy.Uniform.actual [Fintype M] {P : Strategy W M} {u : ℝ}
    (h : P.Uniform u) : P.Capped u := by
  intro b x z
  let t := (P.lesson b).send (W.M.mulVec x)
  let q := (P.lesson b).plan z.1.1 t
  have hq : q.observations ≤ u :=
    Mix.table_every (fun t : Bool × M => P.act t.1 t.2)
      (f := fun _ r => r.observations ≤ u) (fun k => h k.1 k.2) z.1.1 (b,P.parse t)
  have he := q.actual ((P.X b).answer x) (observedBits x) 0 [] z.2
  rw [List.length_nil,Nat.cast_zero,zero_add] at he
  exact he.trans hq

theorem chain_cap (P : Frame W) (b : Bool) (j : Fin m)
    (y : ι → ZMod 2) {d : Fin m → ℝ}
    (hp : ∀ i z, (P i z).Cap (d i)) :
    (chain W P b j y).Every (fun q => q.observations ≤ tail d j.val) := by
  rw [chain,tail_next d j]
  apply Program.budget _ _ _ (hp _ _)
  intro z
  split
  · rename_i h
    intro i
    exact chain_cap P b ⟨j.val+1,h⟩ (update W.stage j y z) hp i
  · rename_i h
    rw [tail_end d (Nat.le_of_not_lt h)]
    intro _
    exact le_rfl
termination_by m - j.val

theorem Teaching.uniform (D : Teaching W M) {d : Fin m → ℝ}
    (h : ∀ t j y, (D.plan t j y).Cap (d j)) :
    D.policy.Uniform (∑ j, d j) := by
  intro b t
  rw [← tail_zero]
  exact chain_cap (D.plan t) b (first W) 0 (h t)

theorem Teaching.capped [Fintype M] (D : Teaching W M) {d : Fin m → ℝ}
    (h : ∀ t j y, (D.plan t j y).Cap (d j)) :
    D.policy.Capped (∑ j, d j) :=
  (D.uniform h).actual

end
end PaperMath.Bridge
