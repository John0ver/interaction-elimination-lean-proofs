module

public import PaperMath.Common.BridgeMain
public import PaperMath.Appendix.N1

/-! N.1, direct converse. On each path, count a read at every input coordinate
in the support of its query. Constant queries may use an arbitrary single
coordinate of their block as a bookkeeping mark. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
variable {ι I : Type*} [Fintype I]

def spread (cover : I → Finset ι) (f : I → ℕ) (i : ι) :=
  ∑ k, if i ∈ cover k then f k else 0

theorem spread_mono (cover : I → Finset ι) {f g : I → ℕ} (h : ∀ k, f k ≤ g k)
    (i : ι) : spread cover f i ≤ spread cover g i := by
  apply Finset.sum_le_sum
  intro k _
  split
  · exact h k
  · exact le_rfl

theorem sum_spread (cover : I → Finset ι) (f : I → ℕ) (D : Finset ι) :
    ∑ i ∈ D, spread cover f i =
      ∑ k, (D.filter (fun i => i ∈ cover k)).card * f k := by
  unfold spread
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

theorem charge (cover : I → Finset ι) (f : I → ℕ) (D : Finset ι) (T : Finset I)
    (h : ∀ k ∈ T, ∃ i ∈ D, i ∈ cover k) :
    ∑ k ∈ T, f k ≤ ∑ i ∈ D, spread cover f i := by
  rw [sum_spread]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset
    (Finset.subset_univ T))
  intro k hk
  obtain ⟨i,hd,hi⟩ := h k hk
  exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hd,hi⟩⟩)

theorem spread_bounds [Fintype ι] (cover : I → Finset ι) (f : I → ℕ)
    (h : ∀ k, (cover k).Nonempty) {s : ℕ} (hcard : ∀ k, (cover k).card ≤ s) :
    ∑ k, f k ≤ ∑ i, spread cover f i ∧ ∑ i, spread cover f i ≤ s * ∑ k, f k := by
  constructor
  · apply charge
    intro k _
    obtain ⟨i,hi⟩ := h k
    exact ⟨i,Finset.mem_univ _,hi⟩
  rw [sum_spread, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card
    (fun i hi => (Finset.mem_filter.mp hi).2)) (hcard k))

end
end PaperMath.Sensors
