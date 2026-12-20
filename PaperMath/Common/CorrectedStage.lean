module

public import PaperMath.Common.CorrectedAttempt
public import PaperMath.Common.GeometricRetries

/-! J.7. The mathematical law, stopping rule and cost are all
on the same product of fresh attempt and fallback observations. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open C2 BSC CandidateVerifier FiniteProductLaw
variable {ι : Type*} [Fintype ι] (adjust : (ι → ZMod 2) → (ι → ZMod 2))

abbrev Run (D : Set (ι → ZMod 2)) (H n J nf : ℕ) :=
  (Fin J → Visit adjust D H n) × (ι → Fin nf → Bool)

/-- The actual whole-stage observation law: fresh attempts and an independent fallback. -/
def runLaw {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (x : ι → ZMod 2) (n J nf : ℕ) (u : Run adjust D H n J nf) : ℝ :=
  RetryFallback.jointWeight (visitLaw adjust F x n) (wordObservationLaw p x nf) u

/-- Only observations are supplied to the stage output rule. -/
def output (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n J nf : ℕ)
    (u : Run adjust D H n J nf) : ι → ZMod 2 :=
  RetryFallback.result (visitOutcome adjust D p H n) J u.1 (binaryMajorityWord u.2)

/-- Natural-valued calls on the complete reached path, including the fallback when reached. -/
def calls (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H n J nf : ℕ)
    (u : Run adjust D H n J nf) : ℕ :=
  RetryFallback.totalCalls (visitOutcome adjust D p H n) (visitCalls adjust D p H n)
    J u.1 (Fintype.card ι * nf)

theorem runLaw_nonneg {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n J nf : ℕ) (u : Run adjust D H n J nf) : 0 ≤ runLaw adjust F x n J nf u :=
  RetryFallback.jointWeight_nonneg (visitLaw_nonneg adjust F hp x n)
    (wordObservationLaw_nonneg p (fun i => by linarith [(hp i).1])
      (fun i => by linarith [(hp i).2]) x nf) u

theorem runLaw_sum {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x : ι → ZMod 2) (n J nf : ℕ) : ∑ u, runLaw adjust F x n J nf u = 1 :=
  RetryFallback.jointWeight_sum (visitLaw_sum adjust F hp x n) (wordObservationLaw_sum p x nf) J


theorem run_bounds {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H n J nf : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (hH : 1 ≤ H)
    {T : ℝ} (hT : 1 ≤ T) (hc : ∀ z ∈ D, tau z D ≤ T)
    (x : ι → ZMod 2) (hx : x ∈ D)
    (ha : 3/4 ≤ ∑ s, wordObservationLaw p x n s * if adjust (binaryMajorityWord s) = x then 1 else 0)
    (hf : 0 < nf) :
    (∑ u, runLaw adjust F x n J nf u *
      (if output adjust D p H n J nf u = x then 0 else 1)) ≤
      3/2 * Real.exp (-(H:ℝ)) + Fintype.card ι * Real.exp (-(nf:ℝ)/32) ∧
    (∑ u, runLaw adjust F x n J nf u * (calls adjust D p H n J nf u : ℝ)) ≤
      3/2 * (Fintype.card ι * (n:ℝ) + (3 * 2^28 : ℝ) * T * H) +
        (1/3:ℝ)^J * (Fintype.card ι * (nf:ℝ)) := by
  let P := visitLaw adjust F x n
  let Q := wordObservationLaw p x nf
  let a := visitOutcome adjust D p H n
  let c := visitCalls adjust D p H n
  have hp0 : ∀ i, 0 ≤ p i := by intro i; linarith [(hp i).1]
  have hpn := visitLaw_nonneg adjust F hp x n
  have hps := visitLaw_sum adjust F hp x n
  have hqn := wordObservationLaw_nonneg p hp0 (fun i => by linarith [(hp i).2]) x nf
  have hqs := wordObservationLaw_sum p x nf
  have hno : RetryFallback.failureMass P a ≤ 1/3 :=
    visit_none_mass_le adjust F hp n x hx ha
  have hw : RetryFallback.wrongSomeMass P a (fun z => z = x) ≤ Real.exp (-(H:ℝ)) := by
    unfold RetryFallback.wrongSomeMass P a
    convert visit_wrong_mass_le adjust F hp x hx n using 1
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    cases visitOutcome adjust D p H n u <;> simp [acceptedWhen]
  have hb : (∑ s, Q s * if binaryMajorityWord s = x then 0 else 1) ≤
      Fintype.card ι * Real.exp (-(nf:ℝ)/32) := by
    simpa only [Q,ite_not] using wordObservationLaw_error p hp0 (fun i => (hp i).2) nf hf x
  have hcost : (∑ s, Q s * ((Fintype.card ι * nf:ℕ):ℝ)) ≤ Fintype.card ι * (nf:ℝ) := by
    rw [← Finset.sum_mul,show ∑ s, Q s = 1 from hqs,one_mul,Nat.cast_mul]
  have h1 := RetryFallback.geometric_risk hpn hps hqn hqs a (fun z => z = x)
    binaryMajorityWord hno hw (εfb := Fintype.card ι * Real.exp (-(nf:ℝ)/32)) (by
      convert hb using 1
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      split_ifs <;> rfl) J
  have h2 := RetryFallback.geometric_calls hpn hps hqn hqs a c (fun _ => Fintype.card ι * nf)
    hno (visit_expected_calls_le adjust F hp hH hT hc x n) hcost J
  rw [RetryFallback.jointExpect_eq_sum] at h1 h2
  refine ⟨?_,h2⟩
  convert h1 using 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  dsimp only [output,a]
  congr 1

end
end PaperMath.Correction
