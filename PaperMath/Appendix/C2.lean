module

public import PaperMath.Common.C2Stage
public import PaperMath.Common.C2CostNumerics

/-! Corollary C.2, final PDF physical pages 37--38. The finite response law,
proposal rule, candidate-dependent C.1 verification, stopped retries, fallback,
and natural-valued calls are the actual objects defined in the imported modules.
The public rule and its finite call cap are chosen before the unknown truth. -/

@[expose] public section
namespace PaperMath
namespace C2
noncomputable section
open scoped Classical
open BSC CandidateVerifier FiniteProductLaw
variable {ι : Type*} [Fintype ι]

/-- Complete mathematical statement of C.2, with the universal constant 2^34.
All rejected proposals and the fallback, when reached, are charged. The output
and call-count rules have no argument for the unknown true word. -/
theorem appendix_C2 (D : Set (ι → ZMod 2)) (hD : ¬ D.Subsingleton)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hrR : Fintype.card ι ≤ R) {delta t0 w : ℝ} (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta))
    (hcert : ∀ z ∈ D, ∃ a : ι → ℝ, IsCertificate z D a ∧ certificateMass a ≤ t0)
    (hw : 0 ≤ w) :
    let L := Real.log (1 / delta)
    let sigma := delta / (m : ℝ)
    let J := attemptCount R
    let H := verificationHeight J sigma
    let np := majoritySamples ((Fintype.card ι : ℝ) + 1)
    let nf := majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
    ∃ F : VerifierFamily D p H, ∃ cap : ℕ,
      (∀ x u, 0 ≤ stageLaw F x np J nf u) ∧
      (∀ x, ∑ u, stageLaw F x np J nf u = 1) ∧
      (∀ u : StageTape D H np J nf, stageCalls D p H np J nf u ≤ cap) ∧
      ∀ x ∈ D,
        (∑ u : StageTape D H np J nf, stageLaw F x np J nf u *
          if RetryFallback.retry (attemptOutcome D p H np) J u.1 = none then 1 else 0) ≤
            1 / (R : ℝ) ^ 3 ∧
        expect (attemptLaw F x np) (fun v : Fin J → AttemptTape D H np =>
          (RetryFallback.attemptCalls (attemptOutcome D p H np) (fun _ => 1) J v : ℝ)) ≤ 5 / 4 ∧
        (∑ u : StageTape D H np J nf, stageLaw F x np J nf u *
          if stageOutcome D p H np J nf u = x then 0 else 1) ≤ sigma ∧
        (∑ u : StageTape D H np J nf, stageLaw F x np J nf u *
          (w * (stageCalls D p H np J nf u : ℝ))) ≤
          (2 ^ 34 : ℝ) * w * (t0 * L + (Fintype.card ι : ℝ) *
            Real.log ((Fintype.card ι : ℝ) + 1) + (Fintype.card ι : ℝ) * L / (R : ℝ) ^ 3) := by
  let L := Real.log (1 / delta)
  let sigma := delta / (m : ℝ)
  let J := attemptCount R
  let H := verificationHeight J sigma
  let np := majoritySamples ((Fintype.card ι : ℝ) + 1)
  let nf := majoritySamples (4 * (Fintype.card ι : ℝ) / sigma)
  have hH : 1 ≤ H := verificationHeight_pos J sigma
  obtain ⟨F⟩ := exists_verifierFamily D hD p hp H hH
  obtain ⟨z, hz⟩ := (Set.not_subsingleton_iff.mp hD).nonempty
  have hcertTau : ∀ z ∈ D, tau z D ≤ t0 := by
    intro z hz
    obtain ⟨a, ha, ham⟩ := hcert z hz
    exact (tau_le_certificate ha).trans ham
  have ht0 : 1 ≤ t0 := (F.one_le_tau z hz).trans (hcertTau z hz)
  have hr : 1 ≤ Fintype.card ι := by
    by_contra hn
    have hc : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc
    have hs := F.q_sum z
    simp at hs
  obtain ⟨hs, hs', _⟩ := confidence_parameters hR hm hd hL
  obtain ⟨cap, hcap⟩ := stageCalls_bounded D p H np J nf
  refine ⟨F, cap, (fun x => stageLaw_nonneg F hp x np J nf),
    (fun x => stageLaw_sum F hp x np J nf), hcap, ?_⟩
  intro x hx
  have hb := stage_bounds F hp hH hr ht0 hcertTau sigma hs hs' J x hx
  have hnum := risk_numeric_bound hR hm hd hL
  have hfee := fee_numeric_bound hR hm hmR hr hrR hd hL ht0
  refine ⟨hb.1.trans (attemptCount_geometric_bound hR), hb.2.1,
    hb.2.2.1.trans (hnum.1.trans hnum.2), ?_⟩
  have hc := mul_le_mul_of_nonneg_left (hb.2.2.2.trans hfee) hw
  calc
    _ = w * ∑ u : StageTape D H np J nf,
        stageLaw F x np J nf u * (stageCalls D p H np J nf u : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ ≤ w * ((2 ^ 34 : ℝ) * (t0 * L + (Fintype.card ι : ℝ) *
        Real.log ((Fintype.card ι : ℝ) + 1) + (Fintype.card ι : ℝ) * L / (R : ℝ) ^ 3)) := hc
    _ = _ := by ring

/-- C.2's singleton case is exact with zero observations and zero fee. -/
theorem appendix_C2_singleton (D : Set (ι → ZMod 2)) (hD : D.Subsingleton)
    {z : ι → ZMod 2} (hz : z ∈ D) (w : ℝ) :
    ∃ law : Unit → ℝ, ∃ output : Unit → (ι → ZMod 2), ∃ calls : Unit → ℕ,
      (∀ u, 0 ≤ law u) ∧ (∑ u, law u = 1) ∧ (∀ u, calls u = 0) ∧
      ∀ x ∈ D, (∀ u, output u = x) ∧
        (∑ u, law u * if output u = x then (0 : ℝ) else 1) = 0 ∧
        (∑ u, law u * (w * (calls u : ℝ))) = 0 := by
  refine ⟨fun _ => 1, fun _ => z, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro u; norm_num
  · simp
  · intro u; rfl
  · intro x hx
    have hxz : z = x := hD hz hx
    subst x
    simp

end
end C2
end PaperMath
