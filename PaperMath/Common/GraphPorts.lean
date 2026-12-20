module

public import PaperMath.Common.GraphMatching

/-! L.5–L.6. A turn at a vertex uses two distinct labelled stubs. A cyclic sequence of turns specifies every matched pair. Invalid specifications do not contribute. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


abbrev Turn (n : ℕ) := Fin n × {p : Fin 8 × Fin 8 // p.1 ≠ p.2}
abbrev Code (n j : ℕ) := Fin j → Turn n
variable {j : ℕ}

theorem turn_card (n : ℕ) : Fintype.card (Turn n) = 56*n := by
  have h : Fintype.card {p : Fin 8 × Fin 8 // p.1 ≠ p.2} = 56 := by decide
  unfold Turn
  rw [Fintype.card_prod,Fintype.card_fin,h,Nat.mul_comm]

theorem code_card (n j : ℕ) : Fintype.card (Code n j) = (56*n)^j := by
  unfold Code
  rw [Fintype.card_fun,turn_card,Fintype.card_fin]

def incoming (p : Turn n) : Stub n := (p.1,p.2.val.1)
def outgoing (p : Turn n) : Stub n := (p.1,p.2.val.2)
def turn (a b : Stub n) (hv : a.1 = b.1) (h : a ≠ b) : Turn n :=
  (a.1,⟨(a.2,b.2),fun he => h (Prod.ext hv he)⟩)

@[simp] theorem incoming_turn (a b : Stub n) (hv : a.1 = b.1) (h : a ≠ b) :
    incoming (turn a b hv h) = a := rfl

@[simp] theorem outgoing_turn (a b : Stub n) (hv : a.1 = b.1) (h : a ≠ b) :
    outgoing (turn a b hv h) = b := Prod.ext hv rfl

def spec (c : Code n j) : Fin j × Bool → Stub n
  | (i,false) => outgoing (c ((finRotate j).symm i))
  | (i,true) => incoming (c i)

def realized (ω : Sample n) (j : ℕ) : Finset (Code n j) :=
  Finset.univ.filter fun c => Function.Injective (spec c) ∧ ω ∈ matchesOn (spec c) Finset.univ

@[simp] theorem mem_realized {ω : Sample n} {c : Code n j} : c ∈ realized ω j ↔
    Function.Injective (spec c) ∧ ∀ i, mate ω (spec c (i,false)) = spec c (i,true) := by
  simp [realized]

theorem code_probability (c : Code n j) (hj : 2*j ≤ n) :
    (4*n)^j * (Finset.univ.filter (fun ω : Sample n => c ∈ realized ω j)).card ≤
      Fintype.card (Sample n) := by
  by_cases hi : Function.Injective (spec c)
  · have he : Finset.univ.filter (fun ω : Sample n => c ∈ realized ω j) =
        matchesOn (spec c) Finset.univ := by
      ext ω
      simp [hi]
    rw [he]
    simpa using matching_bound hi Finset.univ (by simpa)
  · simp [hi]

theorem total_codes (hj : 2*j ≤ n) (hn : 0 < n) :
    (∑ ω : Sample n, (realized ω j).card) ≤ Fintype.card (Sample n) * 14^j := by
  have ht : (∑ ω : Sample n, (realized ω j).card) =
      ∑ c : Code n j, (Finset.univ.filter (fun ω : Sample n => c ∈ realized ω j)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    simp [realized]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*n)^j by positivity)
  rw [ht,Finset.mul_sum]
  calc
    _ ≤ ∑ _c : Code n j, Fintype.card (Sample n) :=
      Finset.sum_le_sum fun c _ => code_probability c hj
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,code_card,smul_eq_mul,
        show 56*n = 4*n*14 by ring,mul_pow]
      ring

end
end PaperMath.Graph
