module

public import PaperMath.Common.StageObservationCap

/-! Keep the pathwise bound on the very same C.2 outcomes and laws
used for the expectation. No unobserved attempt contributes a fee. -/
@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical
universe u
variable {ι : Type u} [Fintype ι]

namespace C2
theorem concrete_charge {D : Set (ι → ZMod 2)} {p : ι → ℝ}
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hr : 1 ≤ Fintype.card ι) (hrR : Fintype.card ι ≤ R) {δ : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1/δ))
    (F : VerifierFamily D p (verificationHeight (attemptCount R) (δ/m)))
    (u : StageTape D (verificationHeight (attemptCount R) (δ/m))
          (majoritySamples ((Fintype.card ι : ℝ) + 1)) (attemptCount R)
          (majoritySamples (4 * (Fintype.card ι : ℝ) / (δ / m)))) :
    (stageCalls D p _ _ _ _ u:ℝ) ≤ Fintype.card ι * observationRate R (Real.log (1/δ)) := by
  have hr1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hs := confidence_parameters hR hm hd hL
  obtain ⟨h1,h2⟩ := verificationHeight_le_seven_L hR hm hmR hd hL
  have hprop := Real.log_le_log (show (0:ℝ)<Fintype.card ι + 1 by positivity)
    (show (Fintype.card ι:ℝ)+1 ≤ R+1 by exact_mod_cast Nat.add_le_add_right hrR 1)
  have hfb : 2 ≤ 4 * (Fintype.card ι:ℝ) / (δ / m) := by
    rw [le_div_iff₀ hs.1]
    linarith [hs.2.1]
  apply stage_charge F hrR (h1.trans h2) _ _ (attemptCount_bounds hR).2
  · exact (majoritySamples_le_log (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hprop.trans hL) (by norm_num))
  · obtain ⟨h3,h4⟩ := fallback_log_le_four_L hR hm hmR hr hrR hd hL
    linarith only [h3,h4,majoritySamples_le_log hfb]
end C2

namespace FiniteCellExecution
theorem exists_with_cap (D : Set (ι → ZMod 2)) (hD : D.Nonempty)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hr : 1 ≤ Fintype.card ι) (hrR : Fintype.card ι ≤ R) {delta t0 : ℝ} (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta))
    (htau : ∀ z ∈ D, tau z D ≤ t0) :
    ∃ D' : FiniteCellExecution D (delta / (m : ℝ))
      (callBound (Fintype.card ι) R t0 (Real.log (1 / delta))),
    ∀ s, (D'.calls s:ℝ) ≤ Fintype.card ι * C2.observationRate R (Real.log (1 / delta)) := by
  obtain ⟨z, hz⟩ := hD
  have ht00 : 0 ≤ t0 := (tau_nonneg z D).trans (htau z hz)
  obtain ⟨hs, _, hLpos⟩ := C2.confidence_parameters hR hm hd hL
  have hB : 0 ≤ callBound (Fintype.card ι) R t0 (Real.log (1 / delta)) := by
    unfold callBound
    have hlog : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (Fintype.card ι) (α := ℝ)])
    have hLL : 0 ≤ Real.log (1 / delta) := by linarith
    positivity
  by_cases hsub : D.Subsingleton
  · refine ⟨{
      Sample := ULift.{u} Unit
      sampleFintype := inferInstance
      law := fun _ _ => 1
      output := fun _ => z
      calls := fun _ => 0
      cap := 0
      law_nonneg := fun _ _ => by norm_num
      law_sum := fun _ => by simp
      calls_cap := fun _ => by rfl
      risk := ?_
      expected_calls := ?_ },?_⟩
    · intro x hx
      have hzx : z = x := hsub hz hx
      simp only [hzx, ite_true, mul_zero, Finset.sum_const_zero]
      exact hs.le
    · intro x hx
      simpa using hB
    · intro _
      change ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (C2.observationRate_nonneg hR (by linarith))
  · have hc : ∀ z ∈ D, ∃ a : ι → ℝ, IsCertificate z D a ∧ certificateMass a ≤ t0 := by
      intro z hz
      exact ⟨optimalCertificate z D, (optimalCertificate_spec z D).1, htau z hz⟩
    obtain ⟨F, cap, hn, hsum, hcap, hperf⟩ :=
      C2.appendix_C2 D hsub p hp hR hm hmR hrR hd hL hc (w := 1) (by norm_num)
    refine ⟨{
      Sample := C2.StageTape D (C2.verificationHeight (C2.attemptCount R) (delta / m))
          (C2.majoritySamples ((Fintype.card ι : ℝ) + 1)) (C2.attemptCount R)
          (C2.majoritySamples (4 * (Fintype.card ι : ℝ) / (delta / m)))
      sampleFintype := inferInstance
      law := fun x => C2.stageLaw F x _ _ _
      output := C2.stageOutcome D p _ _ _ _
      calls := C2.stageCalls D p _ _ _ _
      cap := cap
      law_nonneg := hn
      law_sum := hsum
      calls_cap := hcap
      risk := fun x hx => (hperf x hx).2.2.1
      expected_calls := ?_ },?_⟩
    · intro x hx
      simpa only [callBound, one_mul, mul_one] using (hperf x hx).2.2.2
    · exact C2.concrete_charge hR hm hmR hr hrR hd hL F

end FiniteCellExecution
end
end PaperMath
