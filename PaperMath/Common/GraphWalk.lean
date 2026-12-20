module

public import PaperMath.Common.GraphOrder
public import PaperMath.Common.GraphCut

/-! L.8. Closed labelled walks in the matching model. The initial vertex and the successive outgoing stub numbers determine the entire walk, with repetitions allowed. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def walks (ω : Sample n) (j : ℕ) : Finset (Fin j → Slot n) :=
  Finset.univ.filter fun f => ∀ i, (ω (flipSlot (f i))).1 = (ω (f (finRotate j i))).1

theorem walk_card (ω : Sample n) (j : ℕ) : (walks ω (j+1)).card ≤ n*8^(j+1) := by
  let enc : (Fin (j+1) → Slot n) → Fin n × (Fin (j+1) → Fin 8) :=
    fun f => ((ω (f 0)).1, fun i => (ω (f i)).2)
  have hi : Set.InjOn enc (walks ω (j+1) : Set (Fin (j+1) → Slot n)) := by
    intro f hf g hg he
    have hf' := (Finset.mem_filter.mp hf).2
    have hg' := (Finset.mem_filter.mp hg).2
    have h1 := congrArg Prod.fst he
    have h2 (i : Fin (j+1)) : (ω (f i)).2 = (ω (g i)).2 := congrFun (congrArg Prod.snd he) i
    funext i
    induction i using Fin.induction with
    | zero => exact ω.injective (Prod.ext h1 (h2 0))
    | succ i ih =>
      have hr : finRotate (j+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      apply ω.injective
      apply Prod.ext _ (h2 _)
      rw [← hr,← hf',← hg',ih]
  have h := Finset.card_le_univ ((walks ω (j+1)).image enc)
  rw [Finset.card_image_iff.mpr hi] at h
  simpa [Fintype.card_prod,Fintype.card_fun] using h

theorem walk_sum (ω : Sample n) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((walks ω (j+1)).card:ℝ)) ≤
      (n:ℝ) * ∑ j ∈ Finset.range k, (8:ℝ)^(j+1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact_mod_cast walk_card ω j

theorem walk_geometric (n k : ℕ) :
    (n:ℝ) * (∑ j ∈ Finset.range k, (8:ℝ)^(j+1)) ≤ 8/7 * n * (8:ℝ)^k := by
  simp only [pow_succ,← Finset.sum_mul]
  have h := congrArg (fun x : ℝ => (n:ℝ)*x) (geom_sum_mul (8:ℝ) k)
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem walk_power (h : Large n) :
    (8:ℝ)^depth n ≤ (n:ℝ)^(Real.logb 14 8 / 4) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have h8 := Real.rpow_logb (by norm_num : (0:ℝ) < 14) (by norm_num) (by norm_num : (0:ℝ) < 8)
  have h14 := Real.rpow_logb (by norm_num : (0:ℝ) < 14) (by norm_num) hn
  calc
    _ = (8:ℝ)^(depth n:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (8:ℝ)^(Real.logb 14 n/4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h.depth_le
    _ = ((14:ℝ)^Real.logb 14 8)^(Real.logb 14 n/4) := by rw [h8]
    _ = ((14:ℝ)^Real.logb 14 n)^(Real.logb 14 8/4) := by
      rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    _ = _ := by rw [h14]

theorem walk_exponents (h : Large n) :
    (8/7:ℝ) * n * (8:ℝ)^depth n ≤ 8/7 * (n:ℝ)^(1 + Real.logb 14 8/4) ∧
    (8/7:ℝ) * (n:ℝ)^(1 + Real.logb 14 8/4) < 8/7 * (n:ℝ)^((5:ℝ)/4) := by
  have hn : (1:ℝ) < n := by exact_mod_cast (by have := h.four; omega : 1 < n)
  have hl : Real.logb 14 8 < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),Real.rpow_one]
    norm_num
  constructor
  · rw [Real.rpow_add (by linarith : (0:ℝ) < n),Real.rpow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (walk_power h) (by positivity)
  · exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt hn (by linarith)) (by norm_num)

end
end PaperMath.Graph
