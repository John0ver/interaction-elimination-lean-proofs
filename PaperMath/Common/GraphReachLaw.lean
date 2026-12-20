module

public import PaperMath.Common.GraphReachSum
public import PaperMath.Common.GraphRetryNumbers

/-! L.36. Apply exact sums to the observed proposal, verification and fallback law. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open BSC FixedMass Correction RetryFallback
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {g b : ℕ} {δ : ℝ} {H : Mat b r} {s : Bits b} {p : Fin r → ℝ}

theorem equation_L36 (hr : 16 ≤ r) (hp : Noise p) (ha : Accurate H p δ)
    (F : Verification H s p g δ) (x : Bits r) (hx : x ∈ cell H s) :
    letI : DecidableEq (Fin r) := fun i j => Classical.propDecidable (i = j)
    let μ := visitLaw (adjust H s) F x (samples δ)
    let Y := visitOutcome (adjust H s) (cell H s) p ((r:ℝ)/g) (height δ) (samples δ)
    let J := retries r
    (27/40:ℝ) ≤ ∑ u, μ u * C2.acceptedWhen (fun z => z=x) (Y u) ∧
    (∀ j : ℕ, reach μ Y j ≤ (1/3:ℝ)^j) ∧
    (∑ j ∈ Finset.range J, reach μ Y j) ≤ 3/2 ∧
    reach μ Y J ≤ (1/3:ℝ)^J ∧ (1/3:ℝ)^J ≤ 1/(r:ℝ)^3 := by
  let _ : DecidableEq (Fin r) := fun i j => Classical.propDecidable (i = j)
  intro μ Y J
  have h := reach_sum (visitLaw_nonneg (adjust H s) F hp x (samples δ))
    (visitLaw_sum (adjust H s) F hp x (samples δ)) Y
    (visit_none_mass_le _ F hp _ x hx (ha.success x hx)) J
  exact ⟨visit_correct_mass_ge _ F hp _ x hx (ha.success x hx),h.1,h.2,h.1 J,
    (retries_spec hr).2.2.2.2⟩

theorem observation_mean (hp : Noise p) (F : Verification H s p g δ) (x : Bits r) :
    letI : DecidableEq (Fin r) := fun i j => Classical.propDecidable (i = j)
    let μ := visitLaw (adjust H s) F x (samples δ)
    let Y := visitOutcome (adjust H s) (cell H s) p ((r:ℝ)/g) (height δ) (samples δ)
    let C := visitCalls (adjust H s) (cell H s) p ((r:ℝ)/g) (height δ) (samples δ)
    let J := retries r
    (freshTest hp F).mean x =
      (∑ j ∈ Finset.range J, reach μ Y j) * (∑ u, μ u * (C u:ℝ)) +
      reach μ Y J * (r * (fallback r δ:ℝ)) := by
  let _ : DecidableEq (Fin r) := fun i j => Classical.propDecidable (i = j)
  intro μ Y C J
  have hs := visitLaw_sum (adjust H s) F hp x (samples δ)
  have hq := wordObservationLaw_sum p x (fallback r δ)
  have hb := joint_expected_calls (p := μ) hq Y C (fun _ => Fintype.card (Fin r)*fallback r δ) J
  rw [jointExpect_eq_sum,attempt_cost_exact hs,← Finset.sum_mul,hq,one_mul] at hb
  refine hb.trans ?_
  rw [reach,fallback_probability,Nat.cast_mul,Fintype.card_fin]

end
end PaperMath.Graph
