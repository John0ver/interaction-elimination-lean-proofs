module

public import PaperMath.Common.BridgeVisit
public import PaperMath.Common.FixedStage

/-! The common certificate mass of L.6 determines the number of trials at every candidate. Actual tests stop on the first rejection, and an outside candidate incurs no verification charge. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol BSC CandidateVerifier FiniteProductLaw FixedMass
variable {ι : Type*} [Fintype ι] {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ} {R : ℝ}

namespace Program

def fixedAccept (F : Family D p H R) (z : ι → ZMod 2) : Program ι (Option (ι → ZMod 2)) :=
  let T := verificationTrials R H
  if z ∈ D then
    (verify (F.q z) p (F.q_nonneg z) (F.q_sum z) z T T).map fun b => if b then some z else none
  else pure none

theorem fixedAccept_eval (F : Family D p H R) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x z : ι → ZMod 2) (f : Option (ι → ZMod 2) → ℕ → ℝ) :
    let T := verificationTrials R H
    (fixedAccept F z).eval p (observedBits x) f =
      ∑ w, verificationLaw F x z w * f
        (if z ∈ D ∧ (∀ i, trialReject p T (w i) = false) then some z else none)
        (if z ∈ D then callCount p T T w else 0) := by
  dsimp only [fixedAccept]
  by_cases hz : z ∈ D
  · rw [ite_eq_left hz,map_eval,verify_eval _ _ _ _ hp]
    unfold expect verificationLaw
    apply Finset.sum_congr rfl
    intro w _
    simp [passed,hz]
  · simp [hz,pure_eval,← Finset.sum_mul,verificationLaw_sum F hp]

variable (adjust : (ι → ZMod 2) → (ι → ZMod 2))

def fixedVisit (F : Family D p H R) (n : ℕ) : Program ι (Option (ι → ZMod 2)) :=
  (majority ι n).chain (fun z => fixedAccept F (adjust z))

theorem fixedVisit_gives (F : Family D p H R) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (n : ℕ) :
    (fixedVisit adjust F n).Gives p (observedBits x) (visitLaw adjust F x n)
      (visitOutcome adjust D p R H n) (visitCalls adjust D p R H n) := by
  intro f
  rw [fixedVisit,chain_eval,majority_eval]
  unfold visitLaw
  rw [FiniteKernelLaw.expect_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [fixedAccept_eval F hp]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [add_comm]
  rfl

def fixedRun (F : Family D p H R) (n J nf : ℕ) : Program ι (ι → ZMod 2) :=
  (fixedVisit adjust F n).fallback (majority ι nf) J

theorem fixedRun_gives (F : Family D p H R) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (n J nf : ℕ) :
    (fixedRun adjust F n J nf).Gives p (observedBits x) (runLaw adjust F x n J nf)
      (FixedMass.output adjust D p R H n J nf) (FixedMass.calls adjust D p R H n J nf) :=
  fallback_gives _ _ _ _ _ _ _ (visitLaw_sum adjust F hp x n)
    (fixedVisit_gives adjust F hp x n) _ binaryMajorityWord (fun _ => Fintype.card ι * nf)
    (wordObservationLaw_sum p x nf) (majority_eval p x nf) J

end Program

end
end PaperMath.Bridge
