module

public import PaperMath.Common.CompleteChecks
public import PaperMath.Common.CompletePower
public import PaperMath.Common.CompleteLinear
public import PaperMath.Appendix.J1
public import PaperMath.Appendix.G1

/-! The power-check upper bound J.29. The same integer parameters
work for all inputs, and the fee conclusion uses only L ≥ log R. -/
@[expose] public section
namespace PaperMath.Complete
noncomputable section
open BCH Correction JIsolation
variable {R q h : ℕ} {δ L w γ : ℝ}

theorem full_scale (hr : 1 ≤ R) :
    1 ≤ G R ∧ residualScale R ≤ 128 * G R := by
  have hh := geometricG_packing_lower (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))
  rw [Fintype.card_fin] at hh
  refine ⟨(Acquisition.geometry hr).1.trans (geometricF_le_geometricG _),?_⟩
  unfold residualScale G
  linarith only [hh]

theorem power_fallback (hr : 1 ≤ R) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w*L ≤ 2*γ)
    (hl : Real.log R ≤ L) :
    w * ((L + Real.log R)/(R:ℝ)^2) ≤ 4*γ/(R:ℝ)^2 ∧ 4*γ/(R:ℝ)^2 ≤ 4*(γ*G R) := by
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _),
    (div_le_self (by positivity) (by nlinarith)).trans (by
      linarith only [mul_le_mul_of_nonneg_left (full_scale hr).1 hg])⟩

theorem power_fee (hr : 16 ≤ R) (hq : 3 ≤ q) (hL : 2 ≤ L)
    (hl : Real.log R ≤ L) (hlq : L ≤ q) (hu : (q:ℝ) ≤ 2*L)
    (hh : h ≤ radius R q * ell R) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w*L ≤ 2*γ) :
    γ*h + w*charge R (radius R q) L ≤ 2^46 * (γ*(G R + acquisition R L)) := by
  have hr1 : 1 ≤ R := by omega
  have hL0 : 0 < L := by linarith
  have hG := full_scale hr1
  have hA := acq_floor R hL
  obtain ⟨_,_,h1,h2⟩ := appendix_J27 hr hq
  have h3 := (appendix_J28 hr hq hL hl hu).2.2
  have h4 : (h:ℝ) ≤ (radius R q:ℝ) * ell R := by exact_mod_cast hh
  have h5 := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) R) hL0 hlq).trans hA.2
  have ha : (h:ℝ) ≤ acquisition R L + 768*G R := by linarith only [h1,h4,h5,hG.2]
  have hb := price_mul hw hp hL (R := R) (by norm_num : (0:ℝ) ≤ 4)
    (show R * Real.log ((R:ℝ)/radius R q) ≤ 4 * (R * Real.log (L+1)) by
      linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) R)])
  have hc := certificate_price (R := R) (appendix_J26 hr hq).1 hp hg
  have hd := power_fallback hr1 hw hg hp hl
  have ht : (R:ℝ)/radius R q ≤ 256*G R := by linarith only [h2,hG.2]
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left ha hg,hb,hc,mul_le_mul_of_nonneg_left ht hg,
    hd.1.trans hd.2,mul_nonneg hg hA.1,mul_nonneg hg (zero_le_one.trans hG.1)]

theorem appendix_J29 (hr : 16 ≤ R) {p : Fin R → ℝ} (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hw : 0 ≤ w) (hg : 0 ≤ γ)
    (hm : w * Real.log (1/δ) ≤ 2*γ) (hl : Real.log R ≤ Real.log (1/δ)) :
    ∃ (B : PowerRows R (radius R (precision δ))) (P : Lesson (Fin R) p δ),
      P.bits = B.h ∧ HEq P.H B.H ∧ P.radius = radius R (precision δ) ∧
      P.Reliable ∧ P.Capped (hardCap R (Real.log (1/δ))) ∧
      P.Bounded w γ (2^46 * (γ * (G R + acquisition R (Real.log (1/δ))))) := by
  obtain ⟨hq,hq1,hq2⟩ := precision_spec hd he
  obtain ⟨ht,hu⟩ := appendix_J26 hr hq
  obtain ⟨B⟩ := power_rows (R := R) (by omega) (radius R (precision δ))
  obtain ⟨P,h1,h2,h3,h4,h5,h6⟩ := appendix_J1 B.rank B.separated hp
    (by simpa using hr) ht (by simpa using hu) hd he hw γ
  rw [Fintype.card_fin] at h5 h6
  exact ⟨B,P,h1,h2,h3,h4,h5,fun x =>
    (h6 x).trans (power_fee hr hq (Acquisition.log_eight hd he) hl hq1.le hq2 B.length_le hw hg hm)⟩

end
end PaperMath.Complete
