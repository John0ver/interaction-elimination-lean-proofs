module

public import PaperMath.Common.LocalTools

/-! Composition with a fully adaptive continuation. All records include
the virtual answers, so any paid history, label, stopping decision, or
submission recovered from a record has its original law. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open Transcript
open scoped Classical
variable {ι β : Type*} {s : ℕ}

abbrev Tree (ι β : Type*) (s : ℕ) := QueryTree (Tool ι s) β

def enlarged (x : ι → ZMod 2) (t : Tree ι β s) (f : t.Record → ℝ) :=
  t.expect Tool.noise (fun i => i.trueBit x) f

def primitive (p : ι → ℝ) (x : ι → ZMod 2) :
    (t : Tree ι β s) → (t.Record → ℝ) → ℝ
  | .terminal _,f => f PUnit.unit
  | .query z k,f => z.imitate p x (fun b => primitive p x (k b) (fun r => f ⟨b,r⟩))

def count : (t : Tree ι β s) → t.Record → ℕ
  | .terminal _,_ => 0
  | .query z k,r => z.cost + count (k r.1) r.2

variable {p : ι → ℝ} (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)

include hs hp in
theorem adaptive (x : ι → ZMod 2) (t : Tree ι β s) (f : t.Record → ℝ) :
    primitive p x t f = enlarged x t f := by
  induction t with
  | terminal a => rw [primitive,enlarged,QueryTree.expect_terminal]
  | query z k ih =>
    rw [primitive,z.exact_tool hs hp,enlarged,QueryTree.expect_query]
    exact Finset.sum_congr rfl fun b _ =>
      congrArg (_ * ·) (ih b (fun r => f ⟨b,r⟩))

include hs in
theorem count_le (t : Tree ι β s) (r : t.Record) :
    (count t r:ℝ) ≤ overhead s * t.calls r := by
  induction t with
  | terminal => simp [count,QueryTree.calls]
  | query z k ih =>
    rw [count,QueryTree.calls,Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact add_le_add (z.cost_le hs) (ih r.1 r.2)

theorem nonneg (x : ι → ZMod 2) (t : Tree ι β s) (f : t.Record → ℝ)
    (hf : ∀ r, 0 ≤ f r) : 0 ≤ enlarged x t f :=
  QueryTree.expect_nonneg (fun z => by linarith [z.window.1])
    (fun z => by linarith [z.window.2]) _ _ _ hf

include hs hp in
theorem fee_le (x : ι → ZMod 2) (t : Tree ι β s) (paid : t.Record → ℕ)
    {w γ : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ γ) :
    primitive p x t (fun r => γ * paid r + w * count t r) ≤
      overhead s * enlarged x t (fun r => γ * paid r + w * t.calls r) := by
  rw [adaptive hs hp]
  unfold enlarged QueryTree.expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_left_comm (overhead s)]
  have hn := QueryTree.recordMass_nonneg (p := Tool.noise)
    (fun z => by linarith [z.window.1]) (fun z => by linarith [z.window.2])
    (fun z => z.trueBit x) t r
  apply mul_le_mul_of_nonneg_left _ hn
  have ha := mul_le_mul_of_nonneg_right (overhead_bounds hs).1
    (mul_nonneg hg (Nat.cast_nonneg (α := ℝ) (paid r)))
  linarith only [ha,mul_le_mul_of_nonneg_left (count_le hs t r) hw]

end
end PaperMath.LocalParity
