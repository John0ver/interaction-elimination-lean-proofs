module

public import PaperMath.Common.GraphVolume
public import PaperMath.Common.GraphProbability

/-! L.31. For any single additive error, extra independent rows from the available record separate it from competitors outside the record kernel with the exact collision bound. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open ResidualChecks
variable {b t : ℕ}

abbrev Draw (D : Mat n r) (b : ℕ) := Fin b → rowSpace D
def randomRows (D : Mat n r) (b : ℕ) : Draw D b → ℝ :=
  FiniteProductLaw.weight (uniformRowWeight (rowSpace D))

theorem rows_nonneg (D : Mat n r) (b : ℕ) (R : Draw D b) : 0 ≤ randomRows D b R :=
  FiniteProductLaw.weight_nonneg (uniformRowWeight_nonneg _) R

private theorem uniform_sum_aux {ι : Type} [Fintype ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (F : Fintype W) :
    ∑ w ∈ (@Finset.univ W F), uniformRowWeight W w = 1 := by
  rw [Subsingleton.elim F (Subtype.fintype (Membership.mem W))]
  exact uniformRowWeight_sum W

private theorem uniform_half_aux {ι : Type} [Fintype ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (F : Fintype W)
    (z : ι → ZMod 2) (ho : z ∉ orthogonal W) :
    ∑ w ∈ (@Finset.univ W F), uniformRowWeight W w * flag (dotProduct w.val z = 0) = 1/2 := by
  rw [Subsingleton.elim F (Subtype.fintype (Membership.mem W))]
  refine Eq.trans ?_ (uniform_row_survival_half W z ho)
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : dotProduct w.val z = 0 <;> simp [h]

theorem rows_sum (D : Mat n r) (b : ℕ) : ∑ R, randomRows D b R = 1 :=
  FiniteProductLaw.weight_sum (uniform_sum_aux (rowSpace D) inferInstance) b

def Miss (R : Draw D b) (z : Bits r) := ∀ j, dotProduct (R j).val z = 0

theorem miss_probability (b : ℕ) (z : Bits r) (hz : D.mulVec z ≠ 0) :
    prob (randomRows D b) (fun R => Miss R z) = (1/2:ℝ)^b := by
  have ho : z ∉ orthogonal (rowSpace D) := by
    rw [orthogonal_rowSpace]
    exact hz
  let p := fun _ : Fin b => uniformRowWeight (rowSpace D)
  let A := fun _ : Fin b => fun x : rowSpace D => dotProduct x.val z = 0
  have ha (i : Fin b) : prob (p i) (A i) = 1/2 := by
    exact uniform_half_aux (rowSpace D) inferInstance z ho
  change prob (FiniteCoordinateLaw.weight p) (fun R => ∀ j, A j (R j)) = _
  rw [prob_prod]
  simp [ha]

def Outside (R : Draw D b) (t : ℕ) (x : Bits r) : Prop :=
  ∃ y ∈ smallWords r t, D.mulVec (x+y) ≠ 0 ∧ Miss R (x+y)

theorem outside_one (D : Mat n r) (b : ℕ) (x y : Bits r) :
    prob (randomRows D b) (fun R => D.mulVec (x+y) ≠ 0 ∧ Miss R (x+y)) ≤ (1/2:ℝ)^b := by
  by_cases hz : D.mulVec (x+y) = 0
  · simp [hz,prob,flag]
  · simpa only [hz,ne_eq,not_false_eq_true,true_and] using (miss_probability b (x+y) hz).le

theorem outside_bound (D : Mat n r) (t : ℕ) (x : Bits r) :
    prob (randomRows D (extra r t)) (fun R => Outside R t x) ≤ 1/16 := by
  apply (prob_cover (rows_nonneg _ _) (smallWords r t)
    (fun y R => D.mulVec (x+y) ≠ 0 ∧ Miss R (x+y)) (fun _ h => h)).trans
  apply (Finset.sum_le_sum (fun y _ => outside_one D (extra r t) x y)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans ?_ (checks_survival r t)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast small_card r t

theorem average_choice {α β : Type} [Fintype α] [Fintype β]
    (μ : α → ℝ) (ν : β → ℝ) (hp : ∀ x, 0 ≤ μ x) (hq : ∀ y, 0 ≤ ν y)
    (hs : ∑ x, μ x = 1) (ht : ∑ y, ν y = 1) (E : α → β → Prop)
    {c : ℝ} (he : ∀ y, prob μ (fun x => E x y) ≤ c) :
    ∃ x, prob ν (E x) ≤ c := by
  have hx : ∃ x, 0 < μ x := by
    by_contra! h
    have h0 := Finset.sum_nonpos (s := Finset.univ) fun x _ => h x
    linarith
  obtain ⟨x,hx⟩ := hx
  have hu : (∑ a, μ a * prob ν (E a)) ≤ c := by
    calc
      _ = ∑ y, ν y * prob μ (fun a => E a y) := by
        simp only [prob,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ y, ν y*c := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (he y) (hq y)
      _ = c := by rw [← Finset.sum_mul,ht,one_mul]
  by_contra! h
  have hl : ∑ a, μ a*c < ∑ a, μ a*prob ν (E a) := by
    apply Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (h a).le (hp a))
    exact ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (h x) hx⟩
  rw [← Finset.sum_mul,hs,one_mul] at hl
  exact (not_lt_of_ge hu) hl

end
end PaperMath.Graph
