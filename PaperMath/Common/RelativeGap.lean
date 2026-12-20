module

public import PaperMath.Common.RelativeBaseline
public import PaperMath.Common.RelativeComparison

/-! F.3, closing comparison. The comparison is with literal transmission only. No separation of the adaptive and fixed-linear optima is asserted. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH Fees FixedLesson
variable {m r : ℕ}

variable (m : ℕ) (hr : 16 ≤ r+1)

theorem baseline_factor_pos : 0 < 1 / (4 * constant) :=
  one_div_pos.mpr (mul_pos (by norm_num) constant_pos)

theorem literal_comparison {v : ℝ} (hv : v ≤ 2 * constant * (job m hr).uSum) :
    (1 / (4 * constant)) * separation (r+1) * v ≤ literalFee m hr := by
  have hl := literal_bounds m hr
  apply le_trans _ (hl.1.trans hl.2.1)
  have hn : 0 ≤ separation (r+1) := Real.sqrt_nonneg _
  apply (mul_le_mul_of_nonneg_left hv (mul_nonneg baseline_factor_pos.le hn)).trans
  rw [u_eq,show Fintype.card (World m r) = (m+1)*(r+1) from Masked.card,Nat.cast_mul]
  apply le_of_eq
  calc
    _ = ((m+1:ℕ):ℝ) * (separation (r+1) * residualScale (r+1)) / 2 := by
      have hc := constant_pos
      field_simp
      ring
    _ = _ := by rw [separation_product (Nat.succ_pos _)]

theorem baseline_gap :
    let W := job m hr
    ∃ C : Code r, ∃ B : Code (r+1), ∃ P : W.Scheme (V C B m),
      P.lesson = lesson C B m ∧ W.Performance P (2 * W.uSum) ∧
      (1 / (4 * constant)) * separation (r+1) * worst (W.schemeProfile P) ≤ literalFee m hr ∧
      ∀ S : Classes (World m r), W.Presented S → W.schemeProfile P ∈ S.linear →
        (1 / (4 * constant)) * separation (r+1) * S.pre ≤ literalFee m hr := by
  obtain ⟨C⟩ := code_exists r
  obtain ⟨B⟩ := code_exists (r+1)
  obtain ⟨P,he,hp,hu,_⟩ := direct.{0,0,0} m hr C B
  refine ⟨C,B,P,he,hp,literal_comparison m hr hu,?_⟩
  intro S hs hm
  obtain ⟨_,_,_,h1,_,h2⟩ := infima m hr C B S hs P hp hm
  exact literal_comparison m hr (h1.trans h2)

open Filter in
theorem gap_limit : Tendsto (fun n => (1/(4 * constant)) * separation n) atTop atTop :=
  separation_grows.const_mul_atTop baseline_factor_pos

end
end PaperMath.Relative
