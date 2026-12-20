module

public import PaperMath.Common.CandidateThresholds
public import PaperMath.Common.CandidateRatio

/-! C.1. Joint verification of the likelihood-ratio comparison, the Boolean draw and the full stopped statistics. -/
@[expose] public section
namespace PaperMath.CandidateVerifier.Exact
noncomputable section
open scoped Classical
open BSC FiniteStopping CandidateTrials FiniteProductLaw 


variable {ι : Type*} (p : ι → ℚ) (T : ℕ)

def lastRatio (u : Trial ι T) : ℚ × ℕ :=
  exitRatio (p u.1) T (bitTestCap T) u.2 1

def mismatch (u : Trial ι T) : Bool := decide (10 * T ≤ (lastRatio p T u).1)

theorem trial_eq (hp : ∀ i, 1/8 ≤ (p i:ℝ) ∧ (p i:ℝ) ≤ 3/8)
    (hT : 1 ≤ T) (u : Trial ι T) :
    trialReject (fun i => (p i:ℝ)) T u = mismatch p T u ∧
    trialCalls (fun i => (p i:ℝ)) T u = ((lastRatio p T u).2:ℝ) := by
  obtain ⟨he,hn⟩ := exit_eq (p u.1) (hp u.1).1 (hp u.1).2 T hT (bitTestCap T) u.2
    1 0 (by simp)
  constructor
  · apply Bool.eq_iff_iff.mpr
    unfold trialReject mismatch lastRatio
    constructor
    · intro h
      exact decide_eq_true ((upper_iff T hT _ _ he).mp (of_decide_eq_true h))
    · intro h
      exact decide_eq_true ((upper_iff T hT _ _ he).mpr (of_decide_eq_true h))
  · exact congrArg Nat.cast hn

/-- The observable outcomes coincide on every path, including paths that
reach the duration cap without first leaving the interval. -/
theorem whole_eq (hp : ∀ i, 1/8 ≤ (p i:ℝ) ∧ (p i:ℝ) ≤ 3/8)
    (hT : 1 ≤ T) (w : Fin T → Trial ι T) :
    verifierAccept (fun i => (p i:ℝ)) T w = acceptance (mismatch p T) w ∧
    verifierCalls (fun i => (p i:ℝ)) T w =
      stoppedCost (mismatch p T) (fun u => ((lastRatio p T u).2:ℝ)) T w := by
  have h₁ := funext (fun u => (trial_eq p T hp hT u).1)
  have h₂ := funext (fun u => (trial_eq p T hp hT u).2)
  unfold verifierAccept verifierCalls
  rw [h₁,h₂]
  exact ⟨rfl,rfl⟩

variable [Fintype ι]

/-- A single selection map and a single verifier work at every truth.
They retain the same probability law, risk, expected calls and uniform cap. -/
theorem appendix_C1_rational {z : ι → ZMod 2} {D : Set (ι → ZMod 2)}
    (hz : z ∈ D) (hD : ¬ D.Subsingleton) {a : ι → ℝ}
    (ha : IsCertificate z D a) (hcap : ∀ i, a i ≤ 1)
    (hp : ∀ i, 1/8 ≤ (p i:ℝ) ∧ (p i:ℝ) ≤ 3/8) (H : ℕ) (hH : 1 ≤ H) :
    let b := Nat.clog 2 (2 * Fintype.card ι ^ 2)
    let T := verificationTrials (certificateMass a) H
    let r := fun i => (p i:ℝ)
    ∃ q : ι → ℝ, ∃ select : (Fin b → Bool) → ι,
      Guarantees q r z D (certificateMass a) H ∧
      (∀ x (f : Trial ι T → ℝ),
        (∑ v, ∑ u, pathLaw r x z T (select v) u * f (select v,u))/(2:ℝ)^b =
          ∑ y, trialLaw q r x z T y * f y) ∧
      ∀ w : Fin T → Trial ι T, verifierAccept r T w = acceptance (mismatch p T) w ∧
        verifierCalls r T w =
          stoppedCost (mismatch p T) (fun u => ((lastRatio p T u).2:ℝ)) T w := by
  intro b T' r
  obtain ⟨ht,_,q,_,hs,hd,hG⟩ := appendix_C1 hz hD ha hcap r hp H hH
  obtain ⟨select,hsel⟩ := trial_draw q r b T' hs hd
  have hT : 1 ≤ T' := by
    have ht' : 0 < certificateMass a := zero_lt_one.trans_le ht
    exact Nat.ceil_pos.mpr (by positivity)
  exact ⟨q,select,hG,fun x f => hsel x z f,whole_eq p T' hp hT⟩

end
end PaperMath.CandidateVerifier.Exact
