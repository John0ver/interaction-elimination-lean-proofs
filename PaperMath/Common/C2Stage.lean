module

public import PaperMath.Common.C2AttemptCost
public import PaperMath.Common.RetryFallback

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section
open scoped Classical
open BSC CandidateVerifier FiniteProductLaw
variable {ι : Type*} [Fintype ι]

abbrev StageTape (D : Set (ι → ZMod 2)) (H n J nf : ℕ) :=
  (Fin J → AttemptTape D H n) × (ι → Fin nf → Bool)

/-- The actual whole-stage observation law: fresh attempts and an independent fallback. -/
def stageLaw {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (x : ι → ZMod 2) (n J nf : ℕ) (u : StageTape D H n J nf) : ℝ :=
  RetryFallback.jointWeight (attemptLaw F x n) (wordObservationLaw p x nf) u

/-- Only observations are supplied to the stage output rule. -/
def stageOutcome (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n J nf : ℕ)
    (u : StageTape D H n J nf) : ι → ZMod 2 :=
  RetryFallback.result (attemptOutcome D p H n) J u.1 (binaryMajorityWord u.2)

/-- Natural-valued calls on the complete reached path, including the fallback when reached. -/
def stageCalls (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n J nf : ℕ)
    (u : StageTape D H n J nf) : ℕ :=
  RetryFallback.totalCalls (attemptOutcome D p H n) (attemptCalls D p H n)
    J u.1 (Fintype.card ι * nf)

theorem stageLaw_nonneg {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n J nf : ℕ) (u : StageTape D H n J nf) : 0 ≤ stageLaw F x n J nf u :=
  RetryFallback.jointWeight_nonneg (attemptLaw_nonneg F hp x n)
    (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x nf) u

theorem stageLaw_sum {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n J nf : ℕ) : ∑ u, stageLaw F x n J nf u = 1 :=
  RetryFallback.jointWeight_sum (attemptLaw_sum F hp x n) (wordObservationLaw_sum p x nf) J

theorem stageCalls_bounded (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n J nf : ℕ) :
    ∃ cap : ℕ, ∀ u : StageTape D H n J nf, stageCalls D p H n J nf u ≤ cap := by
  obtain ⟨cap, hcap⟩ := attemptCalls_bounded D p H n
  refine ⟨J * cap + Fintype.card ι * nf, ?_⟩
  intro u
  exact RetryFallback.totalCalls_le_cap (attemptOutcome D p H n) hcap J u.1 (le_refl _)

/-- C.2's actual proposal/verification/fallback composition before the scalar
confidence and cost simplifications. All laws and rules are instantiated. -/
theorem stage_bounds {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (hH : 1 ≤ H) (hr : 1 ≤ Fintype.card ι) {t0 : ℝ} (ht0 : 1 ≤ t0)
    (hcert : ∀ z ∈ D, tau z D ≤ t0) (sigma : ℝ) (hs : 0 < sigma) (hs' : sigma ≤ 1)
    (J : ℕ) (x : ι → ZMod 2) (hx : x ∈ D) :
    let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
    let nf := majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
    (∑ u : StageTape D H n J nf, stageLaw F x n J nf u *
      if RetryFallback.retry (attemptOutcome D p H n) J u.1 = none then 1 else 0) ≤ (1 / 5 : ℝ) ^ J ∧
    expect (attemptLaw F x n) (fun w : Fin J → AttemptTape D H n =>
      (RetryFallback.attemptCalls (attemptOutcome D p H n) (fun _ => 1) J w : ℝ)) ≤ 5 / 4 ∧
    (∑ u : StageTape D H n J nf, stageLaw F x n J nf u *
      if stageOutcome D p H n J nf u = x then 0 else 1) ≤ (J : ℝ) * Real.exp (-(H : ℝ)) + sigma / 4 ∧
    (∑ u : StageTape D H n J nf, stageLaw F x n J nf u * (stageCalls D p H n J nf u : ℝ)) ≤
      (5 / 4 : ℝ) * ((Fintype.card ι : ℝ) * (n : ℝ) + (3 * 2 ^ 28 : ℝ) * t0 * (H : ℝ)) +
        (1 / 5 : ℝ) ^ J * ((Fintype.card ι : ℝ) * (nf : ℝ)) := by
  classical
  let n := majoritySamples ((Fintype.card ι : ℝ) + 1)
  let nf := majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
  have hwrong : RetryFallback.wrongSomeMass (attemptLaw F x n) (attemptOutcome D p H n)
      (fun z => z = x) ≤ Real.exp (-(H : ℝ)) := by
    unfold RetryFallback.wrongSomeMass
    convert attempt_wrong_mass_le F hp x hx n using 1
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    cases attemptOutcome D p H n u <;> simp [acceptedWhen]
  have hfb : (∑ s, wordObservationLaw p x nf s * if binaryMajorityWord s = x then 0 else 1) ≤ sigma / 4 := by
    have h := wordObservationLaw_fallback_error p (fun i => by linarith [(hp i).1])
      (fun i => (hp i).2) hr sigma hs hs' x
    simpa only [ite_not] using h
  have hfc : (∑ s, wordObservationLaw p x nf s * ((Fintype.card ι * nf : ℕ) : ℝ)) ≤
      (Fintype.card ι : ℝ) * (nf : ℝ) := by
    rw [← Finset.sum_mul, wordObservationLaw_sum, one_mul, Nat.cast_mul]
  have h := RetryFallback.retry_fallback_bounds
    (attemptLaw_nonneg F hp x n) (attemptLaw_sum F hp x n)
    (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x nf) (wordObservationLaw_sum p x nf)
    (attemptOutcome D p H n) (attemptCalls D p H n) (fun z => z = x)
    binaryMajorityWord (fun _ => Fintype.card ι * nf)
    (attempt_none_mass_le F hp hr x hx) hwrong
    (attempt_expected_calls_le F hp hH ht0 hcert x n) (εfb := sigma / 4) (by
      convert hfb using 1
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      split_ifs <;> rfl) hfc J
  simp only [RetryFallback.jointExpect_eq_sum] at h
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  convert h.2.2.1 using 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  dsimp only [stageOutcome, n, nf]
  congr 1

end
end C2
end PaperMath
