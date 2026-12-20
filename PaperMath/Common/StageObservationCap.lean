module

public import PaperMath.Common.FiniteCellExecution
public import PaperMath.Common.GeometricBasicBounds

/-! The pathwise counts in F.1. Give the cap as a direct inequality
in the number of actual calls. This includes rejected candidates and
all observations made by a reached fallback. -/
@[expose] public section
namespace PaperMath.C2
noncomputable section
open BSC CandidateVerifier
open scoped Classical
variable {ι : Type*} [Fintype ι] {R m : ℕ} {δ L : ℝ}

def verificationRate (R : ℕ) (L : ℝ) :=
  (2^28:ℝ) * (7*L) * Real.log (2 + 7 * R * L)

def observationRate (R : ℕ) (L : ℝ) :=
  (3 * Real.log (R:ℝ)) * (1024*L + verificationRate R L) + 4096*L

theorem verificationRate_nonneg (R : ℕ) (hL : 0 ≤ L) : 0 ≤ verificationRate R L := by
  have hl : 0 ≤ Real.log (2 + 7 * R * L) :=
    Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg R) hL])
  unfold verificationRate
  positivity

theorem observationRate_nonneg (hR : 16 ≤ R) (hL : 0 ≤ L) :
    0 ≤ observationRate R L := by
  have hr : 0 < Real.log (R:ℝ) := by linarith [log_R_gt_two hR]
  have hv := verificationRate_nonneg R hL
  unfold observationRate
  positivity

theorem verification_charge {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hr : Fintype.card ι ≤ R) (hH : (H:ℝ) ≤ 7*L)
    (z : ι → ZMod 2) (hz : z ∈ D) (v : VerificationTape D H z) :
    (callCount p (verificationTrials (tau z D) H) (verificationTrials (tau z D) H) v:ℝ) ≤
      Fintype.card ι * verificationRate R L := by
  have ht := tau_le_card z D
  have hn : 0 ≤ tau z D * (H:ℝ) := mul_nonneg (tau_nonneg _ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ L := by linarith [show 0 ≤ (H:ℝ) from Nat.cast_nonneg _]
  have hs := mul_le_mul ht hH (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr' : (Fintype.card ι:ℝ) ≤ R := by exact_mod_cast hr
  have hl := Real.log_le_log (show 0 < 2 + tau z D * (H:ℝ) by linarith)
    (show 2 + tau z D * (H:ℝ) ≤ 2 + 7 * R * L by
      linarith only [hs,mul_le_mul_of_nonneg_right hr' hL])
  have hv := (F.guarantees z hz).pathwise_calls v
  rw [verifierCalls_eq_count] at hv
  apply hv.trans
  unfold verificationRate
  rw [show (Fintype.card ι:ℝ) * (2^28 * (7*L) * Real.log (2 + 7*R*L)) =
    2^28 * (Fintype.card ι * (7*L)) * Real.log (2 + 7*R*L) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hl
    (Real.log_nonneg (by linarith)) (by positivity)

theorem attempt_charge {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H n : ℕ}
    (F : VerifierFamily D p H) (hr : Fintype.card ι ≤ R) (hH : (H:ℝ) ≤ 7*L)
    (hn : (n:ℝ) ≤ 1024*L) (u : AttemptTape D H n) :
    (attemptCalls D p H n u:ℝ) ≤ Fintype.card ι * (1024*L + verificationRate R L) := by
  rw [attemptCalls,Nat.cast_add,Nat.cast_mul,mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
  split_ifs with hz
  · exact verification_charge F hr hH _ hz u.2
  · rw [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (verificationRate_nonneg _
      (by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg _]))

theorem stage_charge {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H n J nf : ℕ}
    (F : VerifierFamily D p H) (hr : Fintype.card ι ≤ R) (hH : (H:ℝ) ≤ 7*L)
    (hn : (n:ℝ) ≤ 1024*L) (hf : (nf:ℝ) ≤ 4096*L)
    (hJ : (J:ℝ) ≤ 3*Real.log R) (v : StageTape D H n J nf) :
    (stageCalls D p H n J nf v:ℝ) ≤ Fintype.card ι * observationRate R L := by
  let a := (Fintype.card ι:ℝ) * (1024*L + verificationRate R L)
  have hL : 0 ≤ L := by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg _]
  have ha : 0 ≤ a := by
    have := verificationRate_nonneg R hL
    unfold a
    positivity
  have hc (u : AttemptTape D H n) : attemptCalls D p H n u ≤ ⌊a⌋₊ :=
    Nat.le_floor (attempt_charge F hr hH hn u)
  have h := RetryFallback.totalCalls_le_cap (attemptOutcome D p H n)
    hc J v.1 (le_refl (Fintype.card ι * nf))
  have hh : (stageCalls D p H n J nf v:ℝ) ≤ (J:ℝ) * ⌊a⌋₊ + Fintype.card ι * (nf:ℝ) := by
    unfold stageCalls
    exact_mod_cast h
  have hj : 0 ≤ 3*Real.log R := (Nat.cast_nonneg _).trans hJ
  apply hh.trans
  apply le_trans (add_le_add (mul_le_mul hJ (Nat.floor_le ha) (Nat.cast_nonneg _) hj)
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)))
  unfold a observationRate
  exact le_of_eq (by ring)

end
end PaperMath.C2
