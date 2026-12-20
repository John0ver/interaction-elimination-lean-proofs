module

public import PaperMath.Common.GraphReachLaw

/-! L.36. Separate the actual error into an accepted wrong proposal and an independent fallback multiplied by its reach probability. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
open BSC FixedMass Correction RetryFallback
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {g b : ℕ} {δ : ℝ} {H : Mat b r} {s : Bits b} {p : Fin r → ℝ}

theorem separate_error (hr : 16 ≤ r) (hp : Noise p) (ha : Accurate H p δ)
    (hd : 0 < δ) (he : δ ≤ 1/8)
    (F : Verification H s p g δ) (x : Bits r) (hx : x ∈ cell H s) :
    letI : DecidableEq (Fin r) := fun i j => Classical.propDecidable (i = j)
    let μ := visitLaw (adjust H s) F x (samples δ)
    let Y := visitOutcome (adjust H s) (cell H s) p ((r:ℝ)/g) (height δ) (samples δ)
    let J := retries r
    let A := (∑ j ∈ Finset.range J, reach μ Y j) * wrongSomeMass μ Y (fun z => z = x)
    let B := ∑ w, wordObservationLaw p x (fallback r δ) w *
      if binaryMajorityWord w = x then (0:ℝ) else 1
    (freshTest hp F).error x = A + reach μ Y J * B ∧
    A ≤ 3*δ/32 ∧ B ≤ δ/8 ∧ (freshTest hp F).error x ≤ 3*δ/32 + δ/8 ∧
    3*δ/32 + δ/8 < δ := by
  let _ : DecidableEq (Fin r) := fun i j => Classical.propDecidable (i = j)
  intro μ Y J A B
  have hμ : ∑ u, μ u = 1 := visitLaw_sum _ F hp _ _
  have hq := wordObservationLaw_sum p x (fallback r δ)
  have h0 : ∀ u, 0 ≤ μ u := visitLaw_nonneg _ F hp _ _
  have hrisk : (freshTest hp F).error x = A + reach μ Y J * B := by
    have h := joint_risk_exact hμ hq Y (fun z => z = x) binaryMajorityWord J
    rw [jointExpect_eq_sum] at h
    convert h using 1
    · apply Finset.sum_congr rfl
      intro u _
      congr 1
      split_ifs <;> first | rfl | contradiction
    · unfold A B
      congr 2
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      split_ifs <;> rfl
  have hw : wrongSomeMass μ Y (fun z => z = x) ≤ Real.exp (-(height δ:ℝ)) := by
    unfold wrongSomeMass μ Y
    convert visit_wrong_mass_le (adjust H s) F hp x hx (samples δ) using 1
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    cases visitOutcome (adjust H s) (cell H s) p ((r:ℝ)/g) (height δ) (samples δ) u <;>
      simp [C2.acceptedWhen]
  have h := equation_L36 hr hp ha F x hx
  have hA : A ≤ 3*δ/32 := by
    apply (mul_le_mul h.2.2.1 (hw.trans (appendix_J6 hd he).2.2)
      (wrongSomeMass_nonneg h0 _ _) (by norm_num)).trans_eq
    ring
  have hb := fallback_bound hr hd he
  have hB : B ≤ δ/8 := by
    apply le_trans _ hb.2.2.1
    simpa only [B,ite_not,Fintype.card_fin] using wordObservationLaw_error p hp.nonneg
      (fun i => (hp i).2) _ hb.1 x
  have hj : reach μ Y J ≤ 1 :=
    h.2.2.2.1.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hj0 : 0 ≤ reach μ Y J := by
    rw [reach,fallback_probability]
    exact pow_nonneg (failureMass_nonneg h0 Y) _
  refine ⟨hrisk,hA,hB,?_,by linarith⟩
  rw [hrisk]
  exact add_le_add hA ((mul_le_mul_of_nonneg_left hB hj0).trans
    (mul_le_of_le_one_left (by positivity) hj))

end
end PaperMath.Graph
