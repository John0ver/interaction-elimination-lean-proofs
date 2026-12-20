module

public import PaperMath.Common.BridgeRetry

/-! Deterministic observation limits on tests with an exact joint response law. Count all actual observations, including every failure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript
variable {ι α σ : Type*}

namespace Test
def height : Test ι α → ℕ
  | .out _ => 0
  | .ask _ k => max (height (k false)) (height (k true)) + 1

def limit (a : α) : Test ι α → ℕ → Test ι α
  | .out b, _ => .out b
  | .ask _ _, 0 => .out a
  | .ask i k, n+1 => .ask i fun b => limit a (k b) n

theorem height_limit (a : α) (t : Test ι α) (n : ℕ) :
    (t.limit a n).height ≤ n := by
  induction t generalizing n with
  | out => simp [limit,height]
  | ask i k ih =>
    cases n with
    | zero => simp [limit,height]
    | succ n => exact Nat.succ_le_succ (max_le (ih false n) (ih true n))

theorem eval_limit (a : α) (t : Test ι α) (n : ℕ) (p : ι → ℝ) (x : ι → Bool)
    (f : α → ℕ → ℝ) :
    (t.limit a n).eval p x f =
      t.eval p x (fun b k => if k ≤ n then f b k else f a n) := by
  induction t generalizing n f with
  | out => simp [limit,eval]
  | ask i k ih =>
    cases n with
    | zero =>
      simp only [limit,eval]
      cases x i <;> simp [responseMass,eval_const] <;> ring
    | succ n =>
      simp only [limit,eval,Nat.succ_le_succ_iff]
      apply Finset.sum_congr rfl
      intro b _
      rw [ih b]

end Test

namespace Program

def limited (P : Program ι α) (a : α) (n : ℕ) : Program ι α :=
  ⟨P.law.map (fun t => t.limit a n)⟩

def Cap (P : Program ι α) (u : ℝ) : Prop :=
  P.law.Every fun t => (t.height:ℝ) ≤ u

theorem cap_limited (P : Program ι α) (a : α) (n : ℕ) :
    (P.limited a n).Cap n := fun _ => Nat.cast_le.mpr (Test.height_limit a _ n)

/-- A pathwise bound on the abstract distribution can be imposed on
every private seed, including seeds of zero mass, without changing any
expectation of the joint output and query count. -/
theorem Gives.limited [Fintype σ] {P : Program ι α} {p : ι → ℝ} {x : ι → Bool}
    {w : σ → ℝ} {g : σ → α} {c : σ → ℕ} (h : P.Gives p x w g c)
    (a : α) {n : ℕ} (hc : ∀ s, c s ≤ n) :
    (P.limited a n).Gives p x w g c := by
  intro f
  have he : (P.limited a n).eval p x f =
      P.eval p x (fun b k => if k ≤ n then f b k else f a n) := by
    simp only [eval,Program.limited,Mix.avg_map,Test.eval_limit]
  rw [he,h]
  exact Finset.sum_congr rfl fun s _ => by rw [ite_eq_left (hc s)]

end Program

end
end PaperMath.Bridge
