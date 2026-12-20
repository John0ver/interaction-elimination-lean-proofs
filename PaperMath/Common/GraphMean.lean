module

public import PaperMath.Common.GraphEncode
public import PaperMath.Common.GraphCut

/-! L.6. Finite expectations. Keep the exact 2j in the first estimate, then use the geometric sum. The final bound is strong enough for the integer square root cutoff. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def Z (ω : Sample n) := (short (sampleMat ω) (depth n)).card
def meanZ (n : ℕ) : ℝ :=
  (∑ ω : Sample n, (Z ω : ℝ)) / (Fintype.card (Sample n) : ℝ)
def boundZ (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (14:ℝ)^(j+1)/(2*((j:ℝ)+1))

theorem cycle_mean {j : ℕ} [NeZero j] (hj : 2*j ≤ n) (hn : 0 < n) :
    (∑ ω : Sample n, ((cycles (sampleMat ω) j).card:ℝ)) /
        (Fintype.card (Sample n) : ℝ) ≤ (14:ℝ)^j/(2*j) := by
  have hp : (0:ℝ) < Fintype.card (Sample n) := by exact_mod_cast sample_pos n
  have hj' : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  rw [div_le_div_iff₀ hp (by positivity),mul_comm _ (2*(j:ℝ)),mul_comm ((14:ℝ)^j)]
  exact_mod_cast cycle_sum hj hn

theorem mean_series (h : Large n) : meanZ n ≤ boundZ (depth n) := by
  unfold meanZ Z boundZ
  simp only [short_count,Nat.cast_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hd := Finset.mem_range.mp hj
  have hl : 2*(j+1) ≤ n := (Nat.mul_le_mul_left 2 hd).trans h.half
  simpa using cycle_mean hl h.pos

theorem bound_series (k : ℕ) : boundZ k ≤ (7/13:ℝ)*(14^k-1) := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, (14:ℝ)^j*7 := by
      apply Finset.sum_le_sum
      intro j _
      rw [pow_succ]
      calc
        _ ≤ (14:ℝ)^j*14/2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = _ := by ring
    _ = _ := by
      rw [← Finset.sum_mul,← geom_sum_mul (14:ℝ)]
      ring

theorem expectation (h : Large n) :
    meanZ n ≤ boundZ (depth n) ∧
    boundZ (depth n) ≤ 7/13 * ((14:ℝ)^depth n-1) ∧
    7/13 * ((14:ℝ)^depth n-1) ≤ 7/13 * (n:ℝ)^((1:ℝ)/4) :=
  ⟨mean_series h,bound_series _,by linarith [h.root_bound]⟩

theorem mean_sqrt (h : Large n) : 2 * meanZ n ≤ (Nat.sqrt n:ℝ) := by
  have hb := (mean_series h).trans (bound_series _)
  have hp : 2*(14:ℝ)^depth n ≤ Nat.sqrt n := by exact_mod_cast h.pow_sqrt
  linarith [show (0:ℝ) ≤ (14:ℝ)^depth n by positivity]

def success (n : ℕ) := Finset.univ.filter fun ω : Sample n => Z ω ≤ Nat.sqrt n

theorem success_count (h : Large n) : Fintype.card (Sample n) ≤ 2*(success n).card := by
  let B := (Finset.univ : Finset (Sample n)) \ success n
  have hp : (0:ℝ) < Fintype.card (Sample n) := by exact_mod_cast sample_pos n
  have hs : (0:ℝ) < (Nat.sqrt n:ℝ) := by
    have hs' : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr h.four
    exact_mod_cast (by omega : 0 < Nat.sqrt n)
  have hb : (B.card:ℝ) * Nat.sqrt n ≤ ∑ ω : Sample n, (Z ω:ℝ) := by
    calc
      _ = ∑ _ω ∈ B, (Nat.sqrt n:ℝ) := by simp
      _ ≤ ∑ ω ∈ B, (Z ω:ℝ) := by
        apply Finset.sum_le_sum
        intro ω hω
        have h' := (Finset.mem_sdiff.mp hω).2
        simp [success] at h'
        exact_mod_cast h'.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  have hm := mean_sqrt h
  rw [meanZ,← mul_div_assoc,div_le_iff₀ hp] at hm
  have h2 : 2*(B.card:ℝ) ≤ Fintype.card (Sample n) := by
    apply le_of_mul_le_mul_right _ hs
    linarith
  have h2' : 2*B.card ≤ Fintype.card (Sample n) := by exact_mod_cast h2
  rw [show B.card = Fintype.card (Sample n) - (success n).card by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]] at h2'
  omega

theorem success_exists (h : Large n) : ∃ ω : Sample n, Z ω ≤ Nat.sqrt n := by
  have hh := success_count h
  have hp := sample_pos n
  obtain ⟨ω,hω⟩ := Finset.card_pos.mp (by omega : 0 < (success n).card)
  exact ⟨ω,(Finset.mem_filter.mp hω).2⟩

end
end PaperMath.Graph
