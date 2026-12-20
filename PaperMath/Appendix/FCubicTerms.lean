module

public import PaperMath.Appendix.F3

/-! F.52–F.54. The square-root estimate and weighted proposal and fallback terms. -/
@[expose] public section
namespace PaperMath.Cubic
noncomputable section
open scoped Classical
open FixedLesson
variable {a : ℕ}

/-- F.52, with the intermediate quantity expressed using n and a. -/
theorem estimate_chain (ha : 10 ≤ a) :
    let V := (⊤ : Submodule (ZMod 2) (Fin (h a) → ZMod 2))
    geometricF V ≤ geometricG V ∧ geometricG V ≤ 4 * residualScale (h a) ∧
    4 * residualScale (h a) ≤ 4 * Real.sqrt ((n a:ℝ)^3 * (3 * a + 1)) ∧
    4 * Real.sqrt ((n a:ℝ)^3 * (3 * a + 1)) ≤ (s a:ℝ) := by
  obtain ⟨hf,hg,_⟩ := appendix_F52 ha
  have hl : Real.logb 2 ((R a:ℝ)+1) ≤ 3 * (a:ℝ)+1 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (log_succ ha).le
  have ht : 16 * (3 * (a:ℝ)+1) ≤ n a := by exact_mod_cast sixteen_linear ha
  refine ⟨hf,hg,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (BCH.scale_mono (show h a ≤ R a from Nat.sub_le _ _)).trans
    have he : (R a:ℝ) = (n a:ℝ)^3 := by simp [R]
    apply Real.sqrt_le_sqrt
    rw [← he]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  · rw [← le_div_iff₀' (by norm_num : (0:ℝ)<4),Real.sqrt_le_iff]
    rw [s,Nat.cast_pow]
    have hu := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n a:ℝ)^3)
    exact ⟨by positivity,by linarith only [hu]⟩

namespace Data
variable {ι ρ : Type*} [Fintype ι] (D : Data a ι ρ)

/-- F.53–F.54. The intervening proposal estimate and both terms
after multiplication by the stated observation price. -/
theorem weighted_terms :
    let W := D.job
    W.proposal ≤ 16 * W.L * W.phi ∧ 16 * W.L * W.phi ≤ 32 * W.L * (s a:ℝ) ∧
    W.w * W.proposal ≤ 32 * Real.log 2 * (s a:ℝ) ∧
    W.w * (W.L / (R a:ℝ)^2) = Real.log 2 / (R a:ℝ)^2 := by
  intro W
  have hp : 0 ≤ 16 * W.L := mul_nonneg (by norm_num) (L_pos a).le
  have ha := D.small_proposal.trans (mul_le_mul_of_nonneg_left D.bounds.1 hp)
  have hb : 16 * W.L * W.phi ≤ 32 * W.L * (s a:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left (D.bounds.2.1.trans D.bounds.2.2) hp]
  have he : W.w * W.L = Real.log 2 := D.price
  refine ⟨ha,hb,(mul_le_mul_of_nonneg_left (ha.trans hb) W.wpos.le).trans_eq ?_,?_⟩
  · rw [← he]; ring
  · rw [← mul_div_assoc,he]

end Data

end
end PaperMath.Cubic
