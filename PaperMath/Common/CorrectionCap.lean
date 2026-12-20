module

public import PaperMath.Common.CorrectedStage
public import PaperMath.Common.CorrectionCost

/-! J.8, with a pathwise inequality for the same stopped experiment as J.7. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open C2 CandidateVerifier
variable {ι : Type*} [Fintype ι] {R t : ℕ} {δ T L : ℝ}

def visitBound (R t : ℕ) (T L : ℝ) :=
  R * (300 * Real.log ((R:ℝ)/t)) + (2^31:ℝ)*(T*L)*Real.log (2 + T*L)

def sharp (R t : ℕ) (T L : ℝ) :=
  6*Real.log R * visitBound R t T L + R * (200 * (L + Real.log R))

def hardCap (R : ℕ) (L : ℝ) :=
  (2^36:ℝ) * (R*L) * Real.log (R*L) * Real.log R

theorem verification_cap {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hc : ∀ z ∈ D, tau z D ≤ T) (hH : (H:ℝ) ≤ 4*L)
    (z : ι → ZMod 2) (hz : z ∈ D) (v : VerificationTape D H z) :
    (callCount p (verificationTrials (tau z D) H) (verificationTrials (tau z D) H) v:ℝ) ≤
      (2^31:ℝ)*(T*L)*Real.log (2+T*L) := by
  have hT := (tau_nonneg _ _).trans (hc z hz)
  have hL : 0 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h := mul_le_mul (hc z hz) hH (Nat.cast_nonneg _) hT
  have hn := mul_nonneg (tau_nonneg z D) (Nat.cast_nonneg (α := ℝ) H)
  have hl := Real.log_le_log (show 0 < 2 + tau z D * (H:ℝ) by linarith)
    (show 2 + tau z D * (H:ℝ) ≤ (2 + T*L)^2 by nlinarith [sq_nonneg (T*L)])
  rw [Real.log_pow] at hl
  have hv := (F.guarantees z hz).pathwise_calls v
  rw [verifierCalls_eq_count] at hv
  apply hv.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^28)) hl
    (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
  push_cast
  ring

theorem appendix_J8 (adjust : (ι → ZMod 2) → (ι → ZMod 2))
    {D : Set (ι → ZMod 2)} {p : ι → ℝ} (F : VerifierFamily D p (height δ))
    (hc : ∀ z ∈ D, tau z D ≤ T) (hT : 0 ≤ T)
    (hR : 16 ≤ Fintype.card ι) (ht : 1 ≤ t) (hu : 2*t ≤ Fintype.card ι)
    (hd : 0 < δ) (he : δ ≤ 1/8)
    (v : Run adjust D (height δ) (sample (Fintype.card ι) t)
      (retries (Fintype.card ι)) (fallback (Fintype.card ι) δ)) :
    (calls adjust D p (height δ) _ _ _ v:ℝ) ≤ sharp (Fintype.card ι) t T (Real.log (1/δ)) := by
  let r := Fintype.card ι
  let L := Real.log (1/δ)
  let n := sample r t
  let H := height δ
  let a := visitBound r t T L
  have hL : 0 ≤ L := le_trans (by norm_num) ((confidence hd he).1.trans (confidence hd he).2.1)
  have hlog : 0 ≤ Real.log (2 + T*L) := Real.log_nonneg (by linarith [mul_nonneg hT hL])
  have hs : (n:ℝ) ≤ 300 * Real.log ((r:ℝ)/t) := (appendix_J5 ht hu).2.2.2
  have ha : 0 ≤ a := by
    have hl : 0 ≤ 300 * Real.log ((r:ℝ)/t) := (Nat.cast_nonneg _).trans hs
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hl) (by positivity)
  have hc' (u : Visit adjust D H n) : visitCalls adjust D p H n u ≤ ⌊a⌋₊ := by
    apply Nat.le_floor
    rw [visitCalls,Nat.cast_add,Nat.cast_mul]
    apply add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    split_ifs with hz
    · exact verification_cap F hc (appendix_J6 hd he).2.1 _ hz u.2
    · rw [Nat.cast_zero]
      positivity
  have h := RetryFallback.totalCalls_le_cap (visitOutcome adjust D p H n)
    hc' (retries r) v.1 (le_refl (r * fallback r δ))
  have hh : (calls adjust D p H n (retries r) (fallback r δ) v:ℝ) ≤
      (retries r:ℝ) * ⌊a⌋₊ + r * (fallback r δ:ℝ) := by
    unfold calls
    exact_mod_cast h
  have hj := (retries_spec hR).2.2.2.1
  exact hh.trans (add_le_add (mul_le_mul hj (Nat.floor_le ha) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hj))
    (mul_le_mul_of_nonneg_left (fallback_bound hR hd he).2.2.2 (Nat.cast_nonneg _)))

theorem large_log (hr : 16 ≤ R) (hL : 2 ≤ L) :
    1 ≤ Real.log R ∧ Real.log R ≤ Real.log (R*L) ∧ 1 ≤ Real.log (R*L) := by
  have hr' : 16 ≤ (R:ℝ) := by exact_mod_cast hr
  have h : 1 ≤ Real.log R := by linarith [(Acquisition.logs hr).1]
  have h' := Real.log_le_log (by linarith : 0 < (R:ℝ)) (by nlinarith : (R:ℝ) ≤ R*L)
  exact ⟨h,h',h.trans h'⟩

theorem hardCap_nonneg (hr : 16 ≤ R) (hL : 2 ≤ L) : 0 ≤ hardCap R L := by
  obtain ⟨hl,_,hm⟩ := large_log hr hL
  have h1 : 0 < Real.log R := by linarith
  have h2 : 0 < Real.log (R*L) := by linarith
  have h3 : 0 < L := by linarith
  unfold hardCap
  positivity

theorem sharp_le (hR : 16 ≤ R) (ht : 1 ≤ t) (hT : 0 ≤ T) (htr : T ≤ R)
    (hL : 2 ≤ L) : sharp R t T L ≤ hardCap R L := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hr0 : (0:ℝ) < R := by linarith
  have hl : 0 ≤ L := by linarith
  obtain ⟨ha,hb,hc⟩ := large_log hR hL
  have ha0 : 0 ≤ Real.log R := by linarith
  have hc0 : 0 ≤ Real.log (R*L) := by linarith
  have htL := mul_le_mul_of_nonneg_right htr hl
  have htL' := mul_nonneg hT hl
  have h1 := Real.log_le_log (by positivity : 0 < (R:ℝ)/t)
    (div_le_self hr0.le ht')
  have h2 := Real.log_le_log (show 0 < 2 + T*L by linarith)
    (show 2 + T*L ≤ (R*L)^2 by
      have : 2 ≤ R*L := by nlinarith
      nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at h2
  have h3 : (R:ℝ) * Real.log ((R:ℝ)/t) ≤ R*L*Real.log (R*L) :=
    (mul_le_mul_of_nonneg_left (h1.trans hb) hr0.le).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : (R:ℝ) ≤ R*L) hc0)
  have h4 := mul_le_mul htL h2 (Real.log_nonneg (by linarith)) (by positivity)
  have hp : 0 ≤ (R:ℝ)*L*Real.log (R*L) := by positivity
  have hv : visitBound R t T L ≤ 2^33 * (R*L*Real.log (R*L)) := by
    unfold visitBound
    linarith only [hp,h3,h4]
  have hbL : L + Real.log R ≤ 2 * (L*Real.log (R*L)) := by
    nlinarith
  have hx := mul_le_mul_of_nonneg_left hbL hr0.le
  have hy := mul_le_mul_of_nonneg_left ha hp
  unfold sharp hardCap
  linarith only [hx,hy,hp,mul_le_mul_of_nonneg_right hv ha0]

end
end PaperMath.Correction
