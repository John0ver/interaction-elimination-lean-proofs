module

public import PaperMath.Common.FixedStage
public import PaperMath.Common.StageObservationCap

/-! Count the observations in a visit at common mass T, including those spent testing an incorrect proposal. Use the C.2 heights and finite fallback on every path. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open FixedMass BSC CandidateVerifier C2
variable {ι : Type*} [Fintype ι] {R : ℕ} {L T : ℝ}

theorem prescribed_check_cap {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (ht : T ≤ Fintype.card ι) (hr : Fintype.card ι ≤ R) (hH : (H:ℝ) ≤ 7*L)
    (z : ι → ZMod 2) (hz : z ∈ D) (v : FixedMass.Check ι T H) :
    (callCount p (verificationTrials T H) (verificationTrials T H) v:ℝ) ≤
      Fintype.card ι * verificationRate R L := by
  have hn : 0 ≤ T * (H:ℝ) := mul_nonneg (zero_le_one.trans F.one_le) (Nat.cast_nonneg _)
  have hL : 0 ≤ L := by linarith [show 0 ≤ (H:ℝ) from Nat.cast_nonneg _]
  have hs := mul_le_mul ht hH (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr' : (Fintype.card ι:ℝ) ≤ R := by exact_mod_cast hr
  have hl := Real.log_le_log (show 0 < 2 + T * (H:ℝ) by linarith)
    (show 2 + T * (H:ℝ) ≤ 2 + 7 * R * L by
      linarith only [hs,mul_le_mul_of_nonneg_right hr' hL])
  have hv := (F.guarantees z hz).pathwise_calls v
  rw [verifierCalls_eq_count] at hv
  apply hv.trans
  unfold verificationRate
  rw [show (Fintype.card ι:ℝ) * (2^28 * (7*L) * Real.log (2 + 7*R*L)) =
    2^28 * (Fintype.card ι * (7*L)) * Real.log (2 + 7*R*L) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hl
    (Real.log_nonneg (by linarith)) (by positivity)

theorem prescribed_visit_cap {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H n : ℕ}
    (F : Family D p H T) (ht : T ≤ Fintype.card ι) (hr : Fintype.card ι ≤ R) (hH : (H:ℝ) ≤ 7*L)
    (hn : (n:ℝ) ≤ 1024*L) (u : Visit ι T H n) :
    (visitCalls id D p T H n u:ℝ) ≤ Fintype.card ι * (1024*L + verificationRate R L) := by
  rw [visitCalls,Nat.cast_add,Nat.cast_mul,mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
  split_ifs with hz
  · exact prescribed_check_cap F ht hr hH _ hz u.2
  · rw [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (verificationRate_nonneg _
      (by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg _]))

theorem prescribed_run_cap {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H n J nf : ℕ}
    (F : Family D p H T) (ht : T ≤ Fintype.card ι) (hr : Fintype.card ι ≤ R) (hH : (H:ℝ) ≤ 7*L)
    (hn : (n:ℝ) ≤ 1024*L) (hf : (nf:ℝ) ≤ 4096*L)
    (hJ : (J:ℝ) ≤ 3*Real.log R) (v : Run ι T H n J nf) :
    (calls id D p T H n J nf v:ℝ) ≤ Fintype.card ι * observationRate R L := by
  let a := (Fintype.card ι:ℝ) * (1024*L + verificationRate R L)
  have hL : 0 ≤ L := by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg _]
  have ha : 0 ≤ a := by
    have := verificationRate_nonneg R hL
    unfold a
    positivity
  have hc (u : Visit ι T H n) : visitCalls id D p T H n u ≤ ⌊a⌋₊ :=
    Nat.le_floor (prescribed_visit_cap F ht hr hH hn u)
  have h := RetryFallback.totalCalls_le_cap (visitOutcome id D p T H n)
    hc J v.1 (le_refl (Fintype.card ι * nf))
  have hh : (calls id D p T H n J nf v:ℝ) ≤ (J:ℝ) * ⌊a⌋₊ + Fintype.card ι * (nf:ℝ) := by
    unfold FixedMass.calls
    exact_mod_cast h
  have hj : 0 ≤ 3*Real.log R := (Nat.cast_nonneg _).trans hJ
  apply hh.trans
  apply le_trans (add_le_add (mul_le_mul hJ (Nat.floor_le ha) (Nat.cast_nonneg _) hj)
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)))
  unfold a observationRate
  exact le_of_eq (by ring)

theorem prescribed_cap {D : Set (ι → ZMod 2)} {p : ι → ℝ}
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hr : 1 ≤ Fintype.card ι) (hrR : Fintype.card ι ≤ R) {δ : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1/δ))
    (F : Family D p (verificationHeight (attemptCount R) (δ/m)) T) (ht : T ≤ Fintype.card ι)
    (u : Run ι T (verificationHeight (attemptCount R) (δ/m))
          (majoritySamples ((Fintype.card ι : ℝ) + 1)) (attemptCount R)
          (majoritySamples (4 * (Fintype.card ι : ℝ) / (δ / m)))) :
    (calls id D p T _ _ _ _ u:ℝ) ≤ Fintype.card ι * observationRate R (Real.log (1/δ)) := by
  have hr1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hs := confidence_parameters hR hm hd hL
  obtain ⟨h1,h2⟩ := verificationHeight_le_seven_L hR hm hmR hd hL
  have hprop := Real.log_le_log (show (0:ℝ)<Fintype.card ι + 1 by positivity)
    (show (Fintype.card ι:ℝ)+1 ≤ R+1 by exact_mod_cast Nat.add_le_add_right hrR 1)
  have hfb : 2 ≤ 4 * (Fintype.card ι:ℝ) / (δ / m) := by
    rw [le_div_iff₀ hs.1]
    linarith [hs.2.1]
  apply prescribed_run_cap F ht hrR (h1.trans h2) _ _ (attemptCount_bounds hR).2
  · exact (majoritySamples_le_log (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hprop.trans hL) (by norm_num))
  · obtain ⟨h3,h4⟩ := fallback_log_le_four_L hR hm hmR hr hrR hd hL
    linarith only [h3,h4,majoritySamples_le_log hfb]

end
end PaperMath.Relative
