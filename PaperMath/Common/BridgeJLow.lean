module

public import PaperMath.Common.BridgeJCorrection
public import PaperMath.Common.CheckLowBasis
public import PaperMath.Appendix.J2

/-! J.9–J.16. The selected matrix has exactly the same kernel after passage to a row basis. Track that matrix into the original linear class and keep the two numerical regimes distinct. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation 
variable {R t h : ℕ} {ρ : Type*}

namespace Full
variable (W : Workflow (Fin R) ρ 1) (hm : rowSpace W.M = ⊤)
  (he : W.δ ≤ 1/8) (hp : W.w * W.L ≤ 2*W.γ)

include hm he hp

/-- Use the same basis matrix throughout J.14–J.16 and the actual
bounded observation law. No lower bound on the matched price is needed. -/
theorem checked_branch (hq : 1024 ≤ precision W.δ) (hs : precision W.δ ^ 2 ≤ 4*R) :
    let q := precision W.δ
    let t := lowRadius R q (width q)
    let b := checkBits R (2*t)
    ∃ H₀ : Matrix (Fin b) (Fin R) (ZMod 2), ∃ h ≤ b,
      ∃ H : Matrix (Fin h) (Fin R) (ZMod 2),
      H.rank = h ∧ LinearMap.ker H.mulVecLin = LinearMap.ker H₀.mulVecLin ∧
      LinearMap.ker H.mulVecLin ≠ ⊥ ∧ Separated H t ∧
      ∃ P : Correction.Lesson (Fin R) W.p W.δ,
        P.bits = h ∧ HEq P.H H ∧ P.radius = t ∧ P.Reliable ∧
        P.Capped (hardCap R W.L) ∧
        (fun x _ => P.fee W.w W.γ x) ∈ (Limited.family W (hardCap R W.L)).linear ∧
        ∀ x, P.fee W.w W.γ x ≤ 2^46 * (W.γ * acquisition R W.L) := by
  intro q t b
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  obtain ⟨hl,hq',hv⟩ := appendix_J9 W.δpos he
  obtain ⟨hv₀,hv₁⟩ := wide hq
  obtain ⟨ht,ht',_,hu⟩ := appendix_J11 hq hv₀ hv₁ hs
  obtain ⟨_,hb,_,H₀,_,h,hh,H,hH,_,hk,hne,hsep⟩ :=
    RandomRows.low_basis hr hL hl.le hq hs
  obtain ⟨hcap,P,hb',hH',ht0,hp',hc,_,hfee⟩ := lemma_J1 W hm hH hsep ht
    (by rw [Fintype.card_fin]; exact hu.le) he
  have hc' : P.Capped (hardCap R W.L) := by
    intro s u
    simpa only [Fintype.card_fin] using (hc s u).trans hcap
  refine ⟨H₀,h,hh,H,hH,hk,hne,hsep,P,hb',hH',ht0,hp',hc',
    Limited.correction W P (by rw [hm]; exact le_top) hp' (hardCap_nonneg hr hL) hc',?_⟩
  intro x
  obtain ⟨_,hc₁,hlog⟩ := appendix_J15 hr ht hL (show 1 ≤ precision W.δ by omega) (show 1 ≤ width (precision W.δ) by omega) hq' hv ht'
  have he' := hfee x
  rw [Fintype.card_fin] at he'
  exact he'.trans (low_fee hr ht hL hl.le hs ((Nat.cast_le.mpr hh).trans hb)
    W.wpos.le W.γpos.le hp hc₁ hlog)

omit hp in
theorem whole_branch (hq : precision W.δ < 1024) :
    let P := whole R W.p W.δ
    (fun x _ => P.fee W.w W.γ x) ∈ (Limited.family W 0).linear ∧
    W.γ * R ≤ 1024 * (W.γ * acquisition R W.L) ∧
    ∀ x, P.fee W.w W.γ x ≤ W.γ * R := by
  obtain ⟨ha,hb,hc⟩ := whole_perf (R := R) W.δpos.le W.p W.w W.γ
  refine ⟨Limited.correction W _ (by rw [hm]; exact le_top) ha le_rfl hb,?_,hc⟩
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hq' : W.L < precision W.δ := (appendix_J9 W.δpos he).1
  have hk : W.L ≤ 1024 := by linarith [show (precision W.δ:ℝ) < 1024 by exact_mod_cast hq]
  have h : (R:ℝ) ≤ 1024*((R:ℝ)/W.L) := by
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < W.L)]
    linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) R)]
  have hu : (R:ℝ) ≤ 1024 * acquisition R W.L := by
    linarith only [h,(acq_floor R hL).2]
  linarith only [mul_le_mul_of_nonneg_left hu W.γpos.le]
end Full

end
end PaperMath.Bridge
