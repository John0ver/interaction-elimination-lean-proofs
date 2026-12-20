module

public import PaperMath.Common.GraphVote

/-! L.27. Group the exact rational coordinate error by the subset that flipped, then by its cardinality. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open BSC
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {s : ℕ}

def voteSet (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun w := Finset.univ.filter fun j => w j = true
  invFun A j := decide (j ∈ A)
  left_inv w := by funext i; simp
  right_inv A := by ext i; simp

theorem majority_count (w : Fin s → Bool) :
    majorityBit w = true ↔ s < 2*(voteSet s w).card := by
  have hc : (∑ i, boolValue (w i)) = ((voteSet s w).card:ℝ) := by
    simp [boolValue,voteSet]
  rw [majorityBit,decide_eq_true_eq,hc,div_lt_iff₀ (by norm_num),mul_comm]
  exact_mod_cast Iff.rfl

theorem vote_weight (p : ℚ) (w : Fin s → Bool) :
    (∏ i, if w i then p else 1-p) =
    p^(voteSet s w).card * (1-p)^(s-(voteSet s w).card) := by
  let U := (Finset.univ : Finset (Fin s))
  have he : U.filter (fun j => ¬w j = true) = U \ (voteSet s w) := by
    ext i
    simp [U,voteSet]
  rw [Finset.prod_ite (p := fun j => w j = true) (fun _ => p) (fun _ => 1-p)]
  rw [Finset.prod_const,Finset.prod_const,he,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ,Fintype.card_fin]
  rfl

theorem rate_binomial (p : ℚ) (s : ℕ) :
    rateQ p s = ∑ j ∈ Finset.range (s+1),
      if s < 2*j then (s.choose j:ℚ) * p^j * (1-p)^(s-j) else 0 := by
  let F := fun j : ℕ => p^j * (1-p)^(s-j) * if s < 2*j then 1 else 0
  have he : rateQ p s = ∑ A : Finset (Fin s), F A.card := by
    apply Fintype.sum_equiv (voteSet s)
    intro w
    rw [vote_weight]
    simp only [F,majority_count]
  rw [he,← Finset.powerset_univ,Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_powersetCard j _ F,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hj : s < 2*j <;> simp [F,hj,mul_assoc]

theorem error_binomial (a : Fin r → ℚ) (i : Fin r) (s : ℕ) :
    errorRate (fun j => (a j:ℝ)) s i =
    ((∑ k ∈ Finset.range (s+1),
      if s < 2*k then (s.choose k:ℚ) * (a i)^k * (1-a i)^(s-k) else 0 : ℚ):ℝ) := by
  rw [rate_rational,rate_binomial]

end
end PaperMath.Graph
