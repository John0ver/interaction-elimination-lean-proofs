module

public import PaperMath.Common.BridgeVerify
public import PaperMath.Common.BridgeRetry
public import PaperMath.Common.CorrectedStage

/-! Realization of a corrected majority proposal and its conditional test. An outside-cell proposal reads no verification observations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol BSC C2 CandidateVerifier FiniteProductLaw Correction
variable {ι : Type*} [Fintype ι] {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}

namespace Program

def accept (F : VerifierFamily D p H) (z : ι → ZMod 2) : Program ι (Option (ι → ZMod 2)) :=
  let T := verificationTrials (tau z D) H
  if z ∈ D then
    (verify (F.q z) p (F.q_nonneg z) (F.q_sum z) z T T).map fun b => if b then some z else none
  else pure none

theorem accept_eval (F : VerifierFamily D p H) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x z : ι → ZMod 2) (f : Option (ι → ZMod 2) → ℕ → ℝ) :
    let T := verificationTrials (tau z D) H
    (accept F z).eval p (observedBits x) f =
      ∑ w, verificationLaw F x z w * f
        (if z ∈ D ∧ (∀ i, trialReject p T (w i) = false) then some z else none)
        (if z ∈ D then callCount p T T w else 0) := by
  dsimp only [accept]
  by_cases hz : z ∈ D
  · rw [ite_eq_left hz,map_eval,verify_eval _ _ _ _ hp]
    unfold expect verificationLaw
    apply Finset.sum_congr rfl
    intro w _
    simp [passed,hz]
  · simp [hz,pure_eval,← Finset.sum_mul,verificationLaw_sum F hp]

variable (adjust : (ι → ZMod 2) → (ι → ZMod 2))

def visit (F : VerifierFamily D p H) (n : ℕ) : Program ι (Option (ι → ZMod 2)) :=
  (majority ι n).chain (fun z => accept F (adjust z))

theorem visit_gives (F : VerifierFamily D p H) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (n : ℕ) :
    (visit adjust F n).Gives p (observedBits x) (visitLaw adjust F x n)
      (visitOutcome adjust D p H n) (visitCalls adjust D p H n) := by
  intro f
  rw [visit,chain_eval,majority_eval]
  unfold visitLaw
  rw [FiniteKernelLaw.expect_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [accept_eval F hp]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [add_comm]
  rfl

def corrected (F : VerifierFamily D p H) (n J nf : ℕ) : Program ι (ι → ZMod 2) :=
  (visit adjust F n).fallback (majority ι nf) J

theorem corrected_gives (F : VerifierFamily D p H) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (n J nf : ℕ) :
    (corrected adjust F n J nf).Gives p (observedBits x) (runLaw adjust F x n J nf)
      (Correction.output adjust D p H n J nf) (Correction.calls adjust D p H n J nf) :=
  fallback_gives _ _ _ _ _ _ _ (visitLaw_sum adjust F hp x n)
    (visit_gives adjust F hp x n) _ binaryMajorityWord (fun _ => Fintype.card ι * nf)
    (wordObservationLaw_sum p x nf) (majority_eval p x nf) J

theorem stage_gives (F : VerifierFamily D p H) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (n J nf : ℕ) :
    (corrected id F n J nf).Gives p (observedBits x) (stageLaw F x n J nf)
      (stageOutcome D p H n J nf) (stageCalls D p H n J nf) :=
  corrected_gives id F hp x n J nf

end Program

end
end PaperMath.Bridge
