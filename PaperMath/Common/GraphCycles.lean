module

public import PaperMath.Common.GraphTrail

/-! Labelled circuits and their flags. A flag chooses a first edge and an orientation. A circuit of length j has exactly 2j flags, even in a multigraph. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def cycles (D : Mat n r) (j : ℕ) : Finset (Edges r) :=
  Finset.univ.filter fun F => Circuit D F ∧ F.card = j
def short (D : Mat n r) (k : ℕ) : Finset (Edges r) :=
  Finset.univ.filter fun F => Circuit D F ∧ F.card ≤ k
def flags (D : Mat n r) (j : ℕ) :=
  (cycles D j).biUnion fun F => ({F} : Finset (Edges r)) ×ˢ (F ×ˢ (Finset.univ : Finset Bool))

@[simp] theorem mem_cycles {F : Edges r} {j : ℕ} : F ∈ cycles D j ↔ Circuit D F ∧ F.card = j := by
  simp [cycles]
@[simp] theorem mem_short {F : Edges r} {k : ℕ} : F ∈ short D k ↔ Circuit D F ∧ F.card ≤ k := by
  simp [short]

@[simp] theorem mem_flags {F : Edges r} {d : Fin r × Bool} {j : ℕ} :
    (F,d) ∈ flags D j ↔ (Circuit D F ∧ F.card = j) ∧ d.1 ∈ F := by
  simp [flags]

theorem flags_card (D : Mat n r) (j : ℕ) :
    (flags D j).card = 2*j*(cycles D j).card := by
  unfold flags
  rw [Finset.card_biUnion,Nat.mul_comm (2*j)]
  · apply Finset.sum_const_nat
    intro F hF
    simp [(mem_cycles.mp hF).2,Nat.mul_comm]
  · intro F _ G _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hne (h1.symm.trans h2)

theorem short_count (D : Mat n r) (k : ℕ) :
    (short D k).card = ∑ j ∈ Finset.range k, (cycles D (j+1)).card := by
  induction k with
  | zero =>
    have he : short D 0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro F hF
      obtain ⟨hc,h⟩ := mem_short.mp hF
      exact (not_lt_of_ge h) (Finset.card_pos.mpr hc.1)
    simp [he]
  | succ k ih =>
    have he : short D (k+1) = short D k ∪ cycles D (k+1) := by
      ext F
      simp only [Finset.mem_union,mem_cycles,mem_short]
      grind
    have hd : Disjoint (short D k) (cycles D (k+1)) := by
      apply Finset.disjoint_left.mpr
      intro F hF hG
      have := (mem_short.mp hF).2
      have := (mem_cycles.mp hG).2
      omega
    rw [he,Finset.card_union_of_disjoint hd,ih,Finset.sum_range_succ]

end
end PaperMath.Graph
