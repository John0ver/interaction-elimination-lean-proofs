module

public import PaperMath.Common.BridgeLimit
public import PaperMath.Common.BridgeAttach

/-! A deterministic bound on actual observations for each script, even when a wrong submission terminates the chain. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript
variable {ι κ α β : Type*}

namespace Script

def observations : Script ι β → ℝ
  | .last _ => 0
  | .step _ q => observations q
  | .ask _ k => max (observations (k false)) (observations (k true)) + 1

theorem observations_nonneg (q : Script ι β) : 0 ≤ q.observations := by
  induction q with
  | last => exact le_rfl
  | step _ _ ih => exact ih
  | ask _ _ ih => exact add_nonneg ((ih false).trans (le_max_left _ _)) zero_le_one

theorem actual (q : Script ι β) (u : ℕ → β) (x : ι → Bool) (j : ℕ) (r : Reads ι) (w : Noise ι) :
    ((q.run u x j r w).1.length : ℝ) ≤ (r.length:ℝ) + q.observations := by
  induction q generalizing r j w with
  | last => simp [run,track,QueryTree.evaluate,observations]
  | step b q ih =>
    rw [observations]
    unfold run
    rw [track]
    split
    · exact ih _ _ _
    · simpa [QueryTree.evaluate] using q.observations_nonneg
  | ask i k ih =>
    let b := Bool.xor (x i) (w 0 i)
    have h := ih b j (r ++ [(i,b)]) (fun n => w (n+1))
    apply h.trans
    have hm : (k b).observations ≤ max (k false).observations (k true).observations := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [observations,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    linarith only [hm]

end Script

theorem Test.budget (loc : ι → κ) (g : α → Script κ β) (t : Test ι α) {d : ℝ}
    (hg : ∀ a, (g a).observations ≤ d) :
    (t.attach loc g).observations ≤ t.height + d := by
  induction t with
  | out a => simpa only [attach,height,Nat.cast_zero,zero_add] using hg a
  | ask i k ih =>
    rw [attach,Script.observations,height,Nat.cast_add,Nat.cast_one,Nat.cast_max]
    have h := max_le ((ih false).trans (add_le_add_left (le_max_left _ _) d))
      ((ih true).trans (add_le_add_left (le_max_right _ _) d))
    linarith only [h]

theorem Program.budget [Fintype α] (P : Program ι α) (loc : ι → κ) (G : α → Mix (Script κ β))
    {c d : ℝ} (hp : P.Cap c) (hg : ∀ a, (G a).Every fun q => q.observations ≤ d) :
    (P.liftStage loc G).Every (fun q => q.observations ≤ c + d) := by
  apply Mix.every_bind
  intro i k
  exact (Test.budget loc _ (P.law.val i)
    (Mix.table_every G (f := fun _ q => q.observations ≤ d) hg k)).trans
      (add_le_add_left (hp i) d)

end
end PaperMath.Bridge
