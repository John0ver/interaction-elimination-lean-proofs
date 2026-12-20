module

public import PaperMath.Common.GraphEdges

/-! Finite-event estimates used in L.28–L.31. All nonempty sums and averages below are taken over finite probability spaces. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {α β : Type} [Fintype α] {μ : α → ℝ} {E F : α → Prop}

def flag (P : Prop) : ℝ := if P then 1 else 0
def prob (μ : α → ℝ) (E : α → Prop) : ℝ := ∑ x, μ x * flag (E x)

@[simp] theorem flag_one {P : Prop} (hp : P) : flag P = 1 := by simp [flag,hp]
@[simp] theorem flag_zero {P : Prop} (hp : ¬P) : flag P = 0 := by simp [flag,hp]

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_or (P Q : Prop) : flag (P ∨ Q) ≤ flag P + flag Q := by
  unfold flag
  by_cases hp : P <;> by_cases hq : Q <;> norm_num [hp,hq]

theorem prob_nonneg (h : ∀ x, 0 ≤ μ x) (E : α → Prop) : 0 ≤ prob μ E :=
  Finset.sum_nonneg fun x _ => mul_nonneg (h x) (flag_nonneg _)

theorem prob_mono (h : ∀ x, 0 ≤ μ x) (he : ∀ x, E x → F x) : prob μ E ≤ prob μ F := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (h x)
  by_cases hx : E x
  · rw [flag_one hx,flag_one (he x hx)]
  rw [flag_zero hx]
  exact flag_nonneg _

theorem prob_or (h : ∀ x, 0 ≤ μ x) (E F : α → Prop) :
    prob μ (fun x => E x ∨ F x) ≤ prob μ E + prob μ F := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (flag_or _ _) (h _)

theorem prob_cover (h : ∀ x, 0 ≤ μ x) (S : Finset β) (G : β → α → Prop)
    (hc : ∀ x, E x → ∃ b ∈ S, G b x) :
    prob μ E ≤ ∑ b ∈ S, prob μ (G b) := by
  unfold prob
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h x)
  by_cases hx : E x
  · obtain ⟨b,hb,hg⟩ := hc x hx
    exact (le_of_eq ((flag_one hx).trans (flag_one hg).symm)).trans
      (Finset.single_le_sum (f := fun b => flag (G b x)) (fun _ _ => flag_nonneg _) hb)
  rw [flag_zero hx]
  exact Finset.sum_nonneg fun _ _ => flag_nonneg _

theorem prob_not (h : ∑ x, μ x = 1) (E : α → Prop) :
    prob μ (fun x => ¬E x) = 1 - prob μ E := by
  have he (x) : flag (¬E x) = 1-flag (E x) := by
    by_cases hx : E x <;> simp [flag,hx]
  simp only [prob,he,mul_sub,mul_one,Finset.sum_sub_distrib,h]

theorem prob_markov (h : ∀ x, 0 ≤ μ x) (Y : α → ℝ) (hY : ∀ x, 0 ≤ Y x)
    {t : ℝ} (ht : 0 < t) :
    prob μ (fun x => t < Y x) ≤ (∑ x, μ x * Y x)/t := by
  rw [le_div_iff₀ ht,prob,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h x)
  by_cases hx : t < Y x
  · rw [flag_one hx,one_mul]
    exact hx.le
  rw [flag_zero hx,zero_mul]
  exact hY x

theorem prob_prod {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → α → ℝ) (A : ι → α → Prop) :
    prob (FiniteCoordinateLaw.weight p) (fun x => ∀ i, A i (x i)) =
      ∏ i, prob (p i) (A i) := by
  have h (x : ι → α) : flag (∀ i, A i (x i)) = ∏ i, flag (A i (x i)) := by
    by_cases ha : ∀ i, A i (x i)
    · simp [ha]
    · rw [flag_zero ha]
      push Not at ha
      obtain ⟨i,hi⟩ := ha
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_zero hi)).symm
  simp only [prob,FiniteCoordinateLaw.weight,h,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

end
end PaperMath.Graph
