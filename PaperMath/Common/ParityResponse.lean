module

public import PaperMath.Common.ParityCoin

/-! The full one-step conditional law, including the independent
private coin. The simulated answer reads only observed majorities
and this coin. Equality holds for any real-valued continuation. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open BSC BoundedBlock
open scoped Classical
variable {ι : Type*} [Fintype ι] {s : ℕ} {p : ι → ℝ} {d : ℝ}

def answer {n : ℕ} (observed : ι → Fin n → Bool) (coin : Bool) :=
  vote observed + bit coin

def response (x : ZMod 2) (d : ℝ) (f : ZMod 2 → ℝ) : ℝ :=
  (1 - d) * f x + d * f (x+1)

theorem binary_shift (z y : ZMod 2) (u : ℝ) (f : ZMod 2 → ℝ) :
    (∑ b : Bool, matchingWeight u b * f (z + y + bit b)) =
      response z u f + (if y = 0 then 0 else 1) *
        ((u * f z + (1-u) * f (z+1)) - response z u f) := by
  have hy : y = 0 ∨ y = 1 := (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) y
  rcases hy with rfl|rfl
  · simp [matchingWeight,bit,response]; ring
  · have hz : z + 1 + 1 = z := (show ∀ a : ZMod 2, a + 1 + 1 = a by decide) _
    simp [matchingWeight,bit,hz]

theorem mix {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1/32) (hd : 1/8 ≤ d ∧ d ≤ 3/8)
    (z : ZMod 2) (f : ZMod 2 → ℝ) :
    let u := extra q d
    response z u f + q * ((u * f z + (1-u) * f (z+1)) - response z u f) =
      response z d f := by
  have hh := (extra_spec hq hd).2.2
  dsimp only [response]
  linear_combination (f (z+1) - f z) * hh

def simulated (s : ℕ) (p : ι → ℝ) (d : ℝ) (x : ι → Bool) (f : ZMod 2 → ℝ) : ℝ :=
  ∑ w, flips p (trials s) w *
    ∑ b : Bool, matchingWeight (extra (error s p) d) b *
      f (answer (observationArrayEquiv x (trials s) w) b)

theorem exact_response (hs : 1 ≤ s) (hi : Fintype.card ι ≤ s)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 3/8) (hd : 1/8 ≤ d ∧ d ≤ 3/8)
    (x : ι → Bool) (f : ZMod 2 → ℝ) :
    simulated s p d x f = response (parity x) d f := by
  have hodd : Odd (trials s) := repetitions_odd _
  rw [← mix (small_error hs hi p hp hu) hd]
  unfold simulated
  simp only [answer,xor hodd,binary_shift]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,flips_sum,one_mul]
  congr 1
  rw [error,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

end
end PaperMath.LocalParity
