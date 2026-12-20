module

public import PaperMath.Appendix.DOffsetStage

/-! Worked example D.1. The certificate used on a wrong proposal inside the same retry family. -/
@[expose] public section
namespace PaperMath.OffsetExample
noncomputable section
open scoped Classical
open CandidateVerifier FiniteProductLaw


/-- Every entry marked 1 in the worked certificate has a witness
differing on that coordinate alone. -/
theorem forced : ∀ ell a : ZMod 2, ∀ z : BinaryWord 3,
    z ∈ decode ell a → ∀ i, certificateNat ell a z i = 1 →
      ∃ y ∈ decode ell a, y ≠ z ∧ differingCoordinates z y = {i} := by
  simp only [decode,Set.mem_ofPred_eq]
  decide

theorem minimal (ell a : ZMod 2) (z : BinaryWord 3) (hz : z ∈ decode ell a)
    {v : Fin 3 → ℝ} (hv : IsCertificate z (decode ell a) v) (i : Fin 3) :
    (certificateNat ell a z i : ℝ) ≤ v i := by
  have hi := certificateNat_cap ell a z i
  by_cases he : certificateNat ell a z i = 1
  · obtain ⟨y,hy,hyz,h⟩ := forced ell a z hz i he
    have hb := hv.2 y hy hyz
    simpa [h,he] using hb
  · rw [show certificateNat ell a z i = 0 by omega,Nat.cast_zero]
    exact hv.1 i

/-- The displayed certificate agrees with the very minimizer used by C.2. -/
theorem optimal (ell a : ZMod 2) (z : BinaryWord 3) (hz : z ∈ decode ell a) :
    optimalCertificate z (decode ell a) = fun i => (certificateNat ell a z i : ℝ) := by
  have hm := minimal ell a z hz (optimalCertificate_spec z (decode ell a)).1
  have hu := tau_le_certificate (decoded_certificate ell a z hz).1
  funext i
  refine le_antisymm (le_of_not_gt fun h => ?_) (hm i)
  exact (not_lt_of_ge hu) (Finset.sum_lt_sum (fun j _ => hm j) ⟨i,Finset.mem_univ _,h⟩)

theorem concrete_tau : tau ![0,1,1] (decode 0 1) = 2 := by
  rw [tau,optimal 0 1 _ concrete_wrong_proposal.2.2.2.1]
  exact concrete_wrong_certificate_mass

/-- Exact mass two and false-acceptance probability inside any of the
actual C.2 families, on the branch with the concrete wrong proposal. -/
theorem reached_wrong {p : Fin 3 → ℝ} {H : ℕ}
    (F : C2.VerifierFamily (decode 0 1) p H) :
    let q := F.q ![0,1,1]
    Guarantees q p ![0,1,1] (decode 0 1) 2 H ∧
      expect (trialLaw q p ![1,0,1] ![0,1,1] (verificationTrials 2 H))
        (verifierAccept p (verificationTrials 2 H)) ≤ Real.exp (-(H:ℝ)) ∧
      expect (trialLaw q p ![1,0,1] ![0,1,1] (verificationTrials 2 H))
        (verifierCalls p (verificationTrials 2 H)) ≤
          (2^28:ℝ) * (2 * H + Real.log (2 + 2 * H)) := by
  intro q
  have h := F.guarantees ![0,1,1] concrete_wrong_proposal.2.2.2.1
  rw [concrete_tau] at h
  exact ⟨h,h.false_accept _ concrete_wrong_proposal.2.2.1 (by decide),h.expected_calls _⟩

end
end PaperMath.OffsetExample
