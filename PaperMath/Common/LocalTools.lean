module

public import PaperMath.Common.ParityResponse
public import PaperMath.Common.TranscriptPruning

/-! A public local parity tool in the evidence basis. Coordinates
are a special case. Empty supports are permitted (constant queries). -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open Transcript
open scoped Classical
variable {ι : Type*} {s : ℕ}

def read (z : ZMod 2) := decide (z = 1)
theorem read_bit (b : Bool) : read (bit b) = b := by decide +revert
theorem bit_read (z : ZMod 2) : bit (read z) = z := by decide +revert

structure Tool (ι : Type*) (s : ℕ) where
  support : Finset ι
  arity : support.card ≤ s
  noise : ℝ
  window : 1/8 ≤ noise ∧ noise ≤ 3/8

namespace Tool
variable (t : Tool ι s)

def trueBit (x : ι → ZMod 2) : Bool := read (∑ i : t.support, x i.val)

def cost : ℕ := t.support.card * trials s

def allowed {m : ℕ} (stage : ι → Fin m) (j : ℕ) := ∀ i ∈ t.support, (stage i).val = j

theorem local_only {m : ℕ} {stage : ι → Fin m} {j : ℕ} (ha : t.allowed stage j)
    (i : t.support) : (stage i.val).val = j := ha _ i.property

theorem card : Fintype.card t.support ≤ s := by rw [Fintype.card_coe]; exact t.arity

theorem cost_le (hs : 1 ≤ s) : (t.cost:ℝ) ≤ overhead s := by
  rw [cost,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.arity) (Nat.cast_nonneg _)).trans
    (overhead_bounds hs).2

def imitate (p : ι → ℝ) (x : ι → ZMod 2) (f : Bool → ℝ) :=
  simulated s (fun i : t.support => p i.val) t.noise
    (fun i => read (x i.val)) (fun z => f (read z))

theorem exact_tool (hs : 1 ≤ s) {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (f : Bool → ℝ) :
    t.imitate p x f = ∑ b, responseMass t.noise (t.trueBit x) b * f b := by
  unfold imitate
  rw [exact_response hs t.card (fun i => by linarith [(hp i.val).1])
    (fun i => (hp i.val).2) t.window]
  simp only [parity,bit_read,trueBit]
  generalize (∑ i : t.support, x i.val) = z
  have hz : z = 0 ∨ z = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
  rcases hz with rfl|rfl <;> simp [responseMass,response,read,show (1:ZMod 2)+1 = 0 by decide]
  ring

def singleton (hs : 1 ≤ s) (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (i : ι) : Tool ι s := ⟨{i},by simpa using hs,p i,hp i⟩

theorem singleton_answer (hs : 1 ≤ s) (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (i : ι) (x : ι → ZMod 2) :
    (singleton hs p hp i).trueBit x = read (x i) := by
  unfold trueBit
  rw [Finset.sum_coe_sort]
  simp [singleton]

end Tool
end
end PaperMath.LocalParity
