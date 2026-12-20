module

public import PaperMath.Common.BridgeChain
public import PaperMath.Common.BridgeBounds

/-! Only the program at the actual correct prefix requires a local guarantee. Future stages are charged only if that prefix is reached. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

def Stages (W : Workflow ι ρ m) (P : Frame W) (x : ι → ZMod 2) (ε c : Fin m → ℝ) : Prop :=
  ∀ j, Performs (P j (knownPrefix W.stage x j.val)) (W.p ∘ loc W j)
    (observedBits (currentRestriction W.stage j.val x))
    (currentRestriction W.stage j.val x) (ε j) (c j)

theorem chain_bound (W : Workflow ι ρ m) (P : Frame W) (b : Bool) (j : Fin m)
    (x : ι → ZMod 2) {ε c : Fin m → ℝ} (he : ∀ i, 0 ≤ ε i) (hc : ∀ i, 0 ≤ c i)
    (hp : Stages W P x ε c) :
    Bounds (chain W P b j (knownPrefix W.stage x j.val)) W.p (observedBits x)
      (blockAnswer W.stage b x) j.val (tail ε j.val) (tail c j.val) := by
  rw [chain,tail_next ε j,tail_next c j]
  apply extend _ _ _ (fun i => by linarith [(W.noise i).1])
    (fun i => by linarith [(W.noise i).2]) _ _ _ _ (ε := ε j) (c := c j) (hp j)
  intro z
  split
  · rename_i h
    apply step_bound _ _ _ _ _ _ _ _ (say_iff W b j z x)
      (tail_nonneg he _) (tail_nonneg hc _)
    intro hz
    rw [(update_prefix_iff W.stage j x z).mpr hz]
    exact chain_bound W P b ⟨j.val+1,h⟩ x he hc hp
  · rename_i hn
    rw [tail_end ε (Nat.le_of_not_lt hn),tail_end c (Nat.le_of_not_lt hn)]
    exact last_bound _ _ _ _ _ _ _ (say_iff W b j z x)
termination_by m - j.val

def first (W : Workflow ι ρ m) : Fin m :=
  ⟨0,(D2.block_count_bounds W.stage W.nonempty (by have := W.large; omega)).1⟩

theorem whole_bound (W : Workflow ι ρ m) (P : Frame W) (b : Bool) (x : ι → ZMod 2)
    {ε c : Fin m → ℝ} (he : ∀ i, 0 ≤ ε i) (hc : ∀ i, 0 ≤ c i)
    (hp : Stages W P x ε c) :
    Bounds (chain W P b (first W) 0) W.p (observedBits x) (blockAnswer W.stage b x)
      0 (∑ j, ε j) (∑ j, c j) := by
  have h := chain_bound W P b (first W) x he hc hp
  simp only [show (first W).val = 0 from rfl,prefix_zero,tail_zero] at h
  exact h

structure Teaching (W : Workflow ι ρ m) (M : Type*) where
  width : ℕ
  encode : (ρ → ZMod 2) → M
  write : M → List Bool
  parse : List Bool → M
  size : ∀ t, (write t).length = width
  recover : ∀ t, parse (write t) = t
  plan : M → Frame W

namespace Teaching
variable (D : Teaching W M)

def policy : Strategy W M where
  width := D.width
  encode := D.encode
  write := D.write
  parse := D.parse
  size := D.size
  recover := D.recover
  act b t := chain W (D.plan t) b (first W) 0
  legal b t := chain_legal W (D.plan t) b (first W) 0

theorem performance {ε c : Fin m → ℝ} (he : ∀ i, 0 ≤ ε i) (hc : ∀ i, 0 ≤ c i)
    (hr : ∑ i, ε i ≤ W.δ)
    (hp : ∀ x, Stages W (D.plan (D.encode (W.M.mulVec x))) x ε c) :
    D.policy.Safe ∧ ∀ x b, D.policy.fees x b ≤ W.γ * D.width + W.w * ∑ j, c j := by
  constructor
  · intro b x
    exact (whole_bound W _ b x he hc (hp x)).1.trans hr
  · intro x b
    rw [avg_fee]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (whole_bound W _ b x he hc (hp x)).2 W.wpos.le) _

end Teaching

end
end PaperMath.Bridge
