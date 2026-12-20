module

public import PaperMath.Common.CorrectedStage
public import PaperMath.Common.GraphReachSum

/-! N.1. The identical sum of reach probabilities multiplies both false acceptance and all charges incurred before fallback. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open BSC Correction C2 Graph RetryFallback
variable {ι : Type*} [Fintype ι]

theorem fresh_totals (adjust : (ι → ZMod 2) → (ι → ZMod 2))
    {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H n : ℕ}
    (F : VerifierFamily D p H) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (x : ι → ZMod 2) (hx : x ∈ D)
    (ha : 3/4 ≤ ∑ s, wordObservationLaw p x n s *
      if adjust (binaryMajorityWord s) = x then 1 else 0) (J nf : ℕ) :
    let μ := visitLaw adjust F x n
    let Y := visitOutcome adjust D p H n
    let C := visitCalls adjust D p H n
    let R := ∑ j ∈ Finset.range J, reach μ Y j
    (2/3:ℝ) < 27/40 ∧
    27/40 ≤ ∑ u, μ u * acceptedWhen (fun z => z=x) (Y u) ∧
    (∀ j, reach μ Y j ≤ (1/3:ℝ)^j) ∧ R ≤ 3/2 ∧
    (∑ u, runLaw adjust F x n J nf u *
      (if output adjust D p H n J nf u = x then 0 else 1)) =
        R * wrongSomeMass μ Y (fun z => z=x) +
          reach μ Y J * (∑ w, wordObservationLaw p x nf w *
            if binaryMajorityWord w = x then (0:ℝ) else 1) ∧
    (∑ u, runLaw adjust F x n J nf u * (calls adjust D p H n J nf u : ℝ)) =
        R * (∑ u, μ u * (C u:ℝ)) + reach μ Y J * (Fintype.card ι * (nf:ℝ)) := by
  intro μ Y C R
  have hu : ∑ u, μ u = 1 := visitLaw_sum _ F hp x n
  have hv := wordObservationLaw_sum p x nf
  obtain ⟨hb,hc⟩ := reach_sum (visitLaw_nonneg adjust F hp x n) hu Y
    (visit_none_mass_le _ F hp _ x hx ha) J
  refine ⟨by norm_num, visit_correct_mass_ge _ F hp _ x hx ha,hb,hc,?_,?_⟩
  · have h := joint_risk_exact hu hv Y (fun z => z=x) binaryMajorityWord J
    rw [jointExpect_eq_sum] at h
    convert h using 1
    · apply Finset.sum_congr rfl
      intro u _
      congr 1
      split_ifs <;> first | rfl | contradiction
    · unfold R
      congr 2
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      split_ifs <;> rfl
  · have h := joint_expected_calls (p := μ) hv Y C (fun _ => Fintype.card ι * nf) J
    rw [jointExpect_eq_sum,attempt_cost_exact hu,← Finset.sum_mul,hv,one_mul] at h
    refine h.trans ?_
    rw [reach,fallback_probability,Nat.cast_mul]

end
end PaperMath.Design
