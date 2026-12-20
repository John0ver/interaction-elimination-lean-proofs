module

public import PaperMath.Common.BridgeLimitedFull

/-! Table on p. 97. A fixed power-row policy at L ≥ ln R, with both comparator guarantees for the same policy. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction FixedLesson Design
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)

namespace CostTable

/-- The hypothesis L ≥ ln R suffices even at R = 16. The same
power checks compare with both other classes in the specified subcase. -/
theorem complete (hm : rowSpace W.M = ⊤) (hp : W.Matched) (hl : Real.log R ≤ W.L) :
    let S := classes W
    ∃ (B : PowerRows R (radius R (precision W.δ))) (P : Correction.Lesson (Fin R) W.p W.δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.Reliable ∧ P.Capped (hardCap R W.L) ∧
      lessonProfile W P ∈ (Limited.product W).linear ∧
      worst (lessonProfile W P) ≤ 2^59 * S.lin ∧
      (residualScale R ≤ acquisition R W.L →
        worst (lessonProfile W P) ≤ 2^63 * S.ad ∧ worst (lessonProfile W P) ≤ 2^63 * S.pre) := by
  have hr : 16 ≤ R := by simpa using W.large
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have he : W.δ ≤ 1/8 := by
    have hb := (Real.log_le_log_iff (by linarith : (0:ℝ) < R)
      (one_div_pos.mpr W.δpos)).mp hl
    have hx := (le_div_iff₀ W.δpos).mp (hr'.trans hb)
    linarith
  obtain ⟨B,P,hb,hH,_,hs,hc,hu⟩ :=
    appendix_J29 hr W.noise W.δpos he W.wpos.le W.γpos.le hp.2 hl
  have hmem : lessonProfile W P ∈ (Limited.product W).linear := by
    unfold Limited.product
    rw [Fintype.card_fin]
    exact Limited.correction W P (by rw [hm]; exact le_top) hs
      (hardCap_nonneg hr (Acquisition.log_eight W.δpos he)) hc
  have h : worst (lessonProfile W P) ≤ 2^46 * linear W :=
    (worst_le _).mpr fun x _ => hu x
  obtain ⟨⟨ha,hpre,_⟩,⟨hlin,_⟩,_⟩ := Full.theorem_41 W hm he hp
  refine ⟨B,P,hb,hH,hs,hc,hmem,by linarith only [h,hlin],?_⟩
  intro hd
  have ht := dominates W hd
  constructor <;> linarith only [h,ha,hpre,ht]
end CostTable

end
end PaperMath.Bridge
