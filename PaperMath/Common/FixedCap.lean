module

public import PaperMath.Common.FixedStage
public import PaperMath.Common.GraphCorrectionFee

/-! L.36. A pathwise bound on the number of coordinate observations, including rejected proposals and the fallback. -/
@[expose] public section
namespace PaperMath.FixedMass
noncomputable section
open scoped Classical
open CandidateVerifier Correction Graph
variable {ι : Type*} [Fintype ι] {r : ℕ} {δ T L : ℝ}

theorem check_cap {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hH : (H:ℝ) ≤ 4*L)
    (z : ι → ZMod 2) (hz : z ∈ D) (v : Check ι T H) :
    (callCount p (verificationTrials T H) (verificationTrials T H) v:ℝ) ≤
      (2^31:ℝ)*(T*L)*Real.log (2+T*L) := by
  have hT := zero_le_one.trans F.one_le
  have hL : 0 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h := mul_le_mul_of_nonneg_left hH hT
  have hn := mul_nonneg hT (Nat.cast_nonneg (α := ℝ) H)
  have hl := Real.log_le_log (show 0 < 2 + T * (H:ℝ) by linarith)
    (show 2 + T * (H:ℝ) ≤ (2 + T*L)^2 by nlinarith [sq_nonneg (T*L)])
  rw [Real.log_pow] at hl
  have hv := (F.guarantees z hz).pathwise_calls v
  rw [verifierCalls_eq_count] at hv
  apply hv.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^28)) hl
    (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
  push_cast
  ring

def perVisit (r : ℕ) (T L : ℝ) :=
  r * (13000 * Real.log (L+1)) + (2^31:ℝ)*(T*L)*Real.log (2 + T*L)

theorem bound_cap (hr : 16 ≤ r) (hT : 0 ≤ T) (htr : T ≤ r) (hL : 2 ≤ L) :
    6*Real.log r * perVisit r T L + r * (200*(L+Real.log r)) ≤ hardCap r L := by
  have hr' : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hl : 0 ≤ L := by linarith
  obtain ⟨ha,hb,hc⟩ := large_log hr hL
  have ha0 : 0 ≤ Real.log r := by linarith
  have hc0 : 0 ≤ Real.log (r*L) := by linarith
  have htL := mul_le_mul_of_nonneg_right htr hl
  have htL' := mul_nonneg hT hl
  have h1 := Real.log_le_log (by linarith : 0 < L+1) (by nlinarith : L+1 ≤ r*L)
  have h2 := Real.log_le_log (show 0 < 2 + T*L by linarith)
    (show 2 + T*L ≤ (r*L)^2 by
      have : 2 ≤ r*L := by nlinarith
      nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at h2
  have h3 : (r:ℝ) * Real.log (L+1) ≤ r*L*Real.log (r*L) :=
    (mul_le_mul_of_nonneg_left h1 hr0.le).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : (r:ℝ) ≤ r*L) hc0)
  have h4 := mul_le_mul htL h2 (Real.log_nonneg (by linarith)) (by positivity)
  have hp : 0 ≤ (r:ℝ)*L*Real.log (r*L) := by positivity
  have hv : perVisit r T L ≤ 2^33 * (r*L*Real.log (r*L)) := by
    unfold perVisit
    linarith only [hp,h3,h4]
  have hbL : L + Real.log r ≤ 2 * (L*Real.log (r*L)) := by nlinarith
  have hx := mul_le_mul_of_nonneg_left hbL hr0.le
  have hy := mul_le_mul_of_nonneg_left ha hp
  unfold hardCap
  linarith only [hx,hy,hp,mul_le_mul_of_nonneg_right hv ha0]

theorem path_limit (a : (ι → ZMod 2) → (ι → ZMod 2))
    {D : Set (ι → ZMod 2)} {p : ι → ℝ} (F : Family D p (height δ) T)
    (htr : T ≤ Fintype.card ι) (hr : 16 ≤ Fintype.card ι) (hd : 0 < δ) (he : δ ≤ 1/8)
    (v : Run ι T (height δ) (samples δ) (retries (Fintype.card ι)) (fallback (Fintype.card ι) δ)) :
    (calls a D p T (height δ) _ _ _ v:ℝ) ≤ hardCap (Fintype.card ι) (Real.log (1/δ)) := by
  let r := Fintype.card ι
  let L := Real.log (1/δ)
  let n := samples δ
  let H := height δ
  let B := perVisit r T L
  have hT := zero_le_one.trans F.one_le
  have hL : 2 ≤ L := Acquisition.log_eight hd he
  have hL0 : 0 ≤ L := by linarith
  have hlog : 0 ≤ Real.log (2 + T*L) := Real.log_nonneg (by linarith [mul_nonneg hT hL0])
  have hs : (n:ℝ) ≤ 13000 * Real.log (L+1) := samples_bound hd he
  have ha : 0 ≤ B := by
    have hl : 0 ≤ 13000 * Real.log (L+1) := (Nat.cast_nonneg _).trans hs
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hl) (by positivity)
  have hc (u : Visit ι T H n) : visitCalls a D p T H n u ≤ ⌊B⌋₊ := by
    apply Nat.le_floor
    rw [visitCalls,Nat.cast_add,Nat.cast_mul]
    apply add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    split_ifs with hz
    · exact check_cap F (appendix_J6 hd he).2.1 _ hz u.2
    · rw [Nat.cast_zero]
      positivity
  have h := RetryFallback.totalCalls_le_cap (visitOutcome a D p T H n)
    hc (retries r) v.1 (le_refl (r * fallback r δ))
  have hh : (calls a D p T H n (retries r) (fallback r δ) v:ℝ) ≤
      (retries r:ℝ) * ⌊B⌋₊ + r * (fallback r δ:ℝ) := by
    unfold calls
    exact_mod_cast h
  have hj := (retries_spec hr).2.2.2.1
  apply le_trans _ (bound_cap hr hT htr hL)
  exact hh.trans (add_le_add (mul_le_mul hj (Nat.floor_le ha) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hj))
    (mul_le_mul_of_nonneg_left (fallback_bound hr hd he).2.2.2 (Nat.cast_nonneg _)))

end
end PaperMath.FixedMass
