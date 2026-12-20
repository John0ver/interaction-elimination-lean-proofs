module

public import PaperMath.Common.BridgeScript

/-! The joint response law for success and the total number of observations retained through absorption. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation
variable {ι β T A : Type*}

namespace Script

def avg (p : ι → ℝ) (x : ι → Bool) (truth : ℕ → β) :
    Script ι β → ℕ → (Bool → ℕ → ℝ) → ℝ
  | .last b, j, f => f (decide (b = truth j)) 0
  | .step b q, j, f => if b = truth j then avg p x truth q (j+1) f else f false 0
  | .ask i k, j, f => ∑ b, responseMass (p i) (x i) b *
      avg p x truth (k b) j (fun c n => f c (n+1))

def payoff (f : Bool → ℕ → ℝ) (v : Option (Reads ι × Bool)) : ℝ :=
  let r := v.getD ([],false)
  f r.2 r.1.length

theorem track_mean (p : ι → ℝ) (x : ι → Bool) (truth : ℕ → β) (q : Script ι β)
    (j : ℕ) (r : Reads ι) (f : Bool → ℕ → ℝ) :
    (q.track truth j r).mean p x (payoff f) =
      q.avg p x truth j (fun b n => f b (r.length + n)) := by
  induction q generalizing j r with
  | last => rw [track,QueryTree.mean_terminal,avg]; rfl
  | step b q ih =>
    rw [track,avg]
    split
    · exact ih _ _
    · rw [QueryTree.mean_terminal]; rfl
  | ask i k ih =>
    rw [track,QueryTree.mean_query,avg]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih]
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
    congr 2
    funext c n
    rw [show r.length + 1 + n = r.length + (n+1) by omega]

theorem track_initial (p : ι → ℝ) (x : ι → Bool) (truth : ℕ → β) (q : Script ι β)
    (f : Bool → ℕ → ℝ) :
    (q.track truth 0 []).mean p x (payoff f) = q.avg p x truth 0 f := by
  simp only [track_mean,List.length_nil,zero_add]

end Script

end
end PaperMath.Bridge
