module

public import PaperMath.Appendix.J1
public import PaperMath.Common.LowCheckBits
public import PaperMath.Common.LowPrice

/-! Lemma J.2. Fixed labels, pointwise risk and worst-word mean
fee in the two low-confidence cases. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open JIsolation
variable {R h q t : ℕ} {p : Fin R → ℝ} {δ γ w L : ℝ}

def whole (R : ℕ) (p : Fin R → ℝ) (δ : ℝ) : Lesson (Fin R) p δ where
  bits := R
  H := 1
  rank := by simp
  radius := 0
  test := immediate
  realized := by
    intro s
    refine Or.inl ⟨s,?_,rfl⟩
    intro x hx
    simpa [cell] using (show (1 : Matrix (Fin R) (Fin R) (ZMod 2)).mulVec x = s from hx).symm

theorem whole_perf (hd : 0 ≤ δ) (p : Fin R → ℝ) (w γ : ℝ) :
    (whole R p δ).Reliable ∧ (whole R p δ).Capped 0 ∧
    (whole R p δ).Bounded w γ (γ*R) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simpa [whole,Lesson.atWord,Test.error,immediate] using hd
  · intro s u
    simp [whole,immediate]
  · intro x
    simp [Lesson.fee,Lesson.atWord,whole,Test.mean,immediate]

theorem low_fee (hr : 16 ≤ R) (ht : 1 ≤ t) (hL : 2 ≤ L)
    (hq : L ≤ q) (hrq : q^2 ≤ 4*R)
    (hh : (h:ℝ) ≤ R/(2*q:ℝ)) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w*L ≤ 2*γ)
    (ht' : (R:ℝ)/t ≤ 256*L*Real.log (L+1))
    (hl : Real.log ((R:ℝ)/t) ≤ 8*Real.log (L+1)) :
    γ*h + w*charge R t L ≤ 2^46 * (γ*acquisition R L) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := appendix_J16 hr ht hL hq hrq hh hw hg hp ht' hl
  have hh' : γ * (R/(2*L)) ≤ γ * acquisition R L := by
    have hL0 : 0 < L := by linarith
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL0
      (by linarith : L ≤ 2*L)).trans (acq_floor R hL).2) hg
  unfold charge
  linarith only [ha.trans hh',hb,hc.trans hd,he.trans hf,mul_nonneg hg (acq_floor R hL).1]

theorem appendix_J2 (hr : 16 ≤ R) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hw : 0 ≤ w) (hg : 0 ≤ γ)
    (hm : w * Real.log (1/δ) ≤ 2*γ)
    (hcase : precision δ < 1024 ∨ precision δ ^ 2 ≤ 4*R) :
    ∃ P : Lesson (Fin R) p δ, P.Reliable ∧ P.Capped (hardCap R (Real.log (1/δ))) ∧
    P.Bounded w γ (2^46 * (γ * acquisition R (Real.log (1/δ)))) := by
  let L := Real.log (1/δ)
  let q := precision δ
  have hL : 2 ≤ L := Acquisition.log_eight hd he
  obtain ⟨hq,hq',hv⟩ := appendix_J9 hd he
  by_cases hs : q < 1024
  · obtain ⟨hx,hc,hb⟩ := whole_perf hd.le p w γ
    refine ⟨whole R p δ,hx,fun s u => (hc s u).trans (hardCap_nonneg hr hL),?_⟩
    have h1 : L ≤ 1024 := by linarith [show (q:ℝ) < 1024 by exact_mod_cast hs,
      show L < (q:ℝ) from hq]
    have h2 : (R:ℝ) ≤ 1024*acquisition R L := by
      have hL' : 0 < L := by linarith
      have h3 : (R:ℝ) ≤ 1024*((R:ℝ)/L) := by
        rw [← mul_div_assoc,le_div_iff₀ hL']
        linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) R)]
      linarith only [h3,(acq_floor R hL).2]
    intro x
    apply (hb x).trans
    change _ ≤ 2^46 * (γ*acquisition R L)
    linarith only [mul_le_mul_of_nonneg_left h2 hg,mul_nonneg hg (acq_floor R hL).1]
  · have hq0 : 1024 ≤ q := Nat.le_of_not_lt hs
    have hcase' : q^2 ≤ 4*R := hcase.resolve_left hs
    obtain ⟨hv0,hv1⟩ := wide hq0
    obtain ⟨ht,ht',_,hu⟩ := appendix_J11 hq0 hv0 hv1 hcase'
    obtain ⟨h,hh,H,hH,hsep⟩ := checks_exist (Fin R) ht (by simpa using (show 1 ≤ R by omega))
    rw [Fintype.card_fin] at hh
    have hh' := (Nat.cast_le.mpr hh).trans (appendix_J14 hq0 hcase')
    have hr' : 16 ≤ Fintype.card (Fin R) := by simpa using hr
    obtain ⟨P,_,_,_,hre,hcap,hfee⟩ := appendix_J1 hH hsep hp hr' ht
      (by simpa using hu.le) hd he hw γ
    rw [Fintype.card_fin] at hcap hfee
    obtain ⟨_,hc,hl⟩ := appendix_J15 hr ht hL (show 1 ≤ q by omega)
      (show 1 ≤ width q by omega) hq' hv ht'
    exact ⟨P,hre,hcap,fun x => (hfee x).trans (low_fee hr ht hL hq.le hcase' hh' hw hg hm hc hl)⟩

end
end PaperMath.Correction
