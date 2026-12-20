module

public import PaperMath.Theorem41
public import PaperMath.Appendix.A3

/-! N.1. The three complete-block rows use common constants. At the low endpoint the acquisition term is linear in R. At L ≥ R it is absorbed by the complete geometric values. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction FixedLesson
variable {R : ℕ} {ρ : Type*}

theorem at_eight (R : ℕ) (hR : 16 ≤ R) :
    (R:ℝ)/3 ≤ acquisition R (Real.log 8) ∧ acquisition R (Real.log 8) ≤ R ∧
    fullF R ≤ G R ∧ G R ≤ R := by
  have he : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]; norm_num
  have hl : 2 ≤ Real.log 8 := by linarith [two_thirds_lt_log_two]
  obtain ⟨hlow,hup⟩ := constant_confidence R hl
  have hb : Real.log 8 ≤ 3 := by linarith [Real.log_two_lt_d9]
  refine ⟨(div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hb).trans hlow,
    hup,?_⟩
  exact (appendix_A3 R ⊤ (by omega)).1.2

variable (W : Workflow (Fin R) ρ 1)

theorem large_precision (hl : (R:ℝ) ≤ W.L) :
    W.γ * fullF R ≤ nonlinear W ∧ nonlinear W ≤ 2*(W.γ * fullF R) ∧
    W.γ * G R ≤ linear W ∧ linear W ≤ 2*(W.γ * G R) := by
  have hR : 16 ≤ R := by simpa using W.large
  have ht : 2 ≤ W.L := le_trans (by exact_mod_cast (by omega : 2 ≤ R)) hl
  have h0 := (acq_floor R ht).1
  have hu := acquisition_high hR hl
  have hg : fullF R ≤ G R := geometricF_le_geometricG _
  unfold nonlinear linear
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) W.γpos.le,
    by linarith only [mul_le_mul_of_nonneg_left hu W.γpos.le],
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) W.γpos.le,
    by linarith only [mul_le_mul_of_nonneg_left (hu.trans hg) W.γpos.le]⟩

theorem low_precision (hl : W.L = Real.log 8) :
    W.γ * R / 3 ≤ nonlinear W ∧ nonlinear W ≤ linear W ∧ linear W ≤ 2*(W.γ * R) := by
  have hR : 16 ≤ R := by simpa using W.large
  obtain ⟨h1,h2,h3,h4⟩ := at_eight R hR
  have h0 : 0 ≤ fullF R := (Acquisition.F_pos (R := R) (by omega)).le
  unfold nonlinear linear
  rw [hl]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h1 W.γpos.le,mul_nonneg W.γpos.le h0],
    mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) W.γpos.le,
    by linarith only [mul_le_mul_of_nonneg_left (add_le_add h4 h2) W.γpos.le]⟩

def table (R : ℕ) (L g : ℝ) : ℝ :=
  if L = Real.log 8 then R else if (R:ℝ) ≤ L then g else g + acquisition R L

theorem table_scales (he : W.δ ≤ 1/8) :
    let X := W.γ * table R W.L (fullF R)
    let Y := W.γ * table R W.L (G R)
    X/3 ≤ nonlinear W ∧ nonlinear W ≤ 2 * X ∧ Y/3 ≤ linear W ∧ linear W ≤ 2 * Y := by
  have hR : 16 ≤ R := by simpa using W.large
  have hf : 0 ≤ fullF R := (Acquisition.F_pos (R := R) (by omega)).le
  have hg : 0 ≤ G R := hf.trans (geometricF_le_geometricG _)
  have ha := (acq_floor R (Acquisition.log_eight W.δpos he)).1
  dsimp only [table]
  split_ifs with hl hh
  · obtain ⟨h1,h2,h3⟩ := low_precision W hl
    exact ⟨h1,h2.trans h3,h1.trans h2,h3⟩
  · obtain ⟨h1,h2,h3,h4⟩ := large_precision W hh
    exact ⟨(div_le_self (mul_nonneg W.γpos.le hf) (by norm_num)).trans h1,h2,
      (div_le_self (mul_nonneg W.γpos.le hg) (by norm_num)).trans h3,h4⟩
  · have h1 := mul_nonneg W.γpos.le (add_nonneg hf ha)
    have h2 := mul_nonneg W.γpos.le (add_nonneg hg ha)
    unfold nonlinear linear
    exact ⟨by linarith only [h1],by linarith only [h1],by linarith only [h2],by linarith only [h2]⟩

theorem complete_table (hm : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (S : Classes (Fin R)) (hs : W.Presented S)
    {f g} (hb : Built W f g) (hf : f ∈ S.initial) (hg : g ∈ S.linear) :
    let X := W.γ * table R W.L (fullF R)
    let Y := W.γ * table R W.L (G R)
    X / (3*2^15) ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ 2^47 * X ∧
    Y / (3*2^13) ≤ S.lin ∧ S.lin ≤ 2^47 * Y := by
  obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,_⟩ := theorem_41 W hm he hp S hs hb hf hg
  obtain ⟨a,b,c,d⟩ := table_scales W he
  exact ⟨by linarith only [a,h1],h2,by linarith only [b,h3],
    by linarith only [c,h4],by linarith only [d,h5]⟩

end
end PaperMath.Design
