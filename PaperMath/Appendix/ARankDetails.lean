module

public import PaperMath.Appendix.AScaleGrowth

/-! A.14 and A.15, followed by a matching lower bound for the bounded-width confidence scale. -/
@[expose] public section
namespace PaperMath.RankSums
noncomputable section
open scoped Classical


variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ] {m : ℕ}

def rootTerm (r : ℕ) := Real.sqrt ((r:ℝ) * Real.logb 2 ((r:ℝ)+1))

theorem rootTerm_mono : Monotone rootTerm := by
  intro i j h
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (by exact_mod_cast h)
    (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1))
    (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)

/-- Keep the intermediate square-root sum of A.14. -/
theorem appendix_A14 (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) :
    let d := ((Fintype.card ι - A.rank : ℕ):ℝ)
    let r := stageWidth stage
    let W := fun j : Fin m => stageKnowledge (rowSpace A) stage j.val
    (∑ j, geometricF (W j)) ≤ ∑ j, geometricG (W j) ∧
    (∑ j, geometricG (W j)) ≤ d + 3 * ∑ j, rootTerm (r j) ∧
    d + 3 * (∑ j, rootTerm (r j)) ≤ d + (3 / Real.log 2) * Lambda r := by
  intro d r W
  refine ⟨Finset.sum_le_sum fun j _ => geometricF_le_geometricG (W j),?_,?_⟩
  · have h (j) : geometricG (W j) ≤
        ((r j:ℝ) - Module.finrank (ZMod 2) (W j)) + 3 * rootTerm (r j) := by
      have hn : Module.finrank (ZMod 2) (W j) ≤ r j := by
        simpa only [Module.finrank_pi,r,stageWidth] using (W j).finrank_le
      exact (appendix_A4 (W j)).2.2.2.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rootTerm_mono hn) (by norm_num)))
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at ht
    exact ht.trans_eq (congrArg (fun z => z + 3 * ∑ j, rootTerm (r j))
      (stage_rank_deficiency_sum A stage))
  · have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      sqrt_rank_logb_le (le_refl (r j)) (hr j)
    rw [← Finset.sum_div] at h
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by unfold Lambda; ring))

/-- A.15 with a maximizing block, even if some widths vanish. -/
theorem appendix_A15 [Nonempty κ] (r : κ → ℕ) :
    let f := fun j => Real.sqrt (r j:ℝ) * Real.log ((r j:ℝ)+1)
    ∃ i, (∀ j, f j ≤ f i) ∧ P r ≤ Q r * f i ∧ Q r * f i ≤ Q r * Lambda r := by
  intro f
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,fun j => hmax j (Finset.mem_univ j),?_,?_⟩
  · unfold P Q
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hh := mul_le_mul_of_nonneg_left (hmax j hj) (Real.sqrt_nonneg (r j:ℝ))
    unfold f at *
    rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hh
    exact hh
  · apply mul_le_mul_of_nonneg_left _ (Q_nonneg r)
    exact Finset.single_le_sum (s := Finset.univ) (f := f)
      (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by simp))) hi

theorem bounded_width_lower (r : κ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hr : ∀ j, 1 ≤ r j) (hb : ∀ j, r j ≤ k) :
    Real.log 2 / Real.sqrt k * (∑ j, (r j:ℝ)) ≤ Lambda r := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  apply le_trans _ (log_two_mul_Q_le_Lambda r hr)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [Q,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  exact (Real.mul_self_sqrt (Nat.cast_nonneg (r j))).symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hb j)) (Real.sqrt_nonneg _))

/-- Explicit linear lower and upper constants uniform in the record rank. -/
theorem bounded_width_scale (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    {k : ℕ} (hk : 1 ≤ k) (hr : ∀ j, 1 ≤ stageWidth stage j)
    (hb : ∀ j, stageWidth stage j ≤ k) :
    let c := 9 * (Real.log 2 / Real.sqrt k)
    let L := 9 * (((Fintype.card ι - A.rank : ℕ) : ℝ) + Lambda (stageWidth stage))
    0 < c ∧ c * Fintype.card ι ≤ L ∧ L ≤ 9 * (1 + Real.log ((k:ℝ)+1)) * Fintype.card ι := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := bounded_width_lower (stageWidth stage) hk hr hb
  rw [← Nat.cast_sum,stageWidth_sum] at h
  dsimp only
  have hd : 0 ≤ ((Fintype.card ι - A.rank : ℕ):ℝ) := Nat.cast_nonneg _
  exact ⟨by positivity,by linarith only [h,hd],appendix_A_bounded_block_scale A stage k hr hb⟩

end
end PaperMath.RankSums
