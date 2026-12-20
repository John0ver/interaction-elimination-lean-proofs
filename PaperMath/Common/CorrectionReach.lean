module

public import PaperMath.Common.RetryReachedCost
public import PaperMath.Appendix.J1

/-! J.7. Reach probabilities, false acceptance and fallback costs on the actual correction distribution at the given label and truth. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open C2 BSC CandidateVerifier FiniteProductLaw RetryFallback
variable {ι : Type*} [Fintype ι] {δ : ℝ} {t h : ℕ}
  {H : Matrix (Fin h) ι (ZMod 2)} (s : Word (Fin h)) {p : ι → ℝ}
  (F : VerifierFamily (cell H s) p (height δ)) (x : Word ι)

abbrev trialLaw := visitLaw (propose H t s) F x (sample (Fintype.card ι) t)
abbrev response (t : ℕ) (δ : ℝ) (p : ι → ℝ) (H : Matrix (Fin h) ι (ZMod 2)) (s : Word (Fin h)) :=
  visitOutcome (propose H t s) (cell H s) p (height δ) (sample (Fintype.card ι) t)

variable (hs : Separated H t) (hx : x ∈ cell H s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
  (hR : 16 ≤ Fintype.card ι) (ht : 1 ≤ t) (hu : 2*t ≤ Fintype.card ι)
  (hd : 0 < δ) (he : δ ≤ 1/8)

include hs hx hp hR ht hu hd he in
theorem appendix_J7_actual :
    let R := Fintype.card ι
    let J := retries R
    let a := response t δ p H s
    let P := trialLaw (t := t) s F x
    (∀ i : Fin J, reachProb P a J i.val ≤ (1/3:ℝ)^i.val) ∧
    (∑ i : Fin J, reachProb P a J i.val) ≤ 3/2 ∧
    reachProb P a J J ≤ 1/(R:ℝ)^3 ∧
    expect P (fun w : Fin J → _ => wrongValue (fun z => z = x) (retry a J w)) ≤
      3*δ/32 ∧ 3*δ/32 + δ/8 < δ := by
  intro R J a P
  have hn := appendix_J5 ht hu
  have hprop := proposal_mass hs s hp hn.1 ht hn.2.2.1 hx
  have hpn := visitLaw_nonneg (propose H t s) F hp x (sample R t)
  have hps := visitLaw_sum (propose H t s) F hp x (sample R t)
  have hf : failureMass P a ≤ 1/3 :=
    visit_none_mass_le (propose H t s) F hp (sample R t) x hx hprop
  have hw : wrongSomeMass P a (fun z => z = x) ≤ δ/16 := by
    apply le_trans _ (appendix_J6 hd he).2.2
    unfold wrongSomeMass P a trialLaw response
    convert visit_wrong_mass_le (propose H t s) F hp x hx (sample R t) using 1
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    cases visitOutcome (propose H t s) (cell H s) p (height δ) (sample R t) u <;>
      simp [acceptedWhen]
  obtain ⟨h₁,h₂,h₃⟩ := reached_bounds hpn hps a hf J
  exact ⟨h₁,h₂,h₃.trans (retries_spec hR).2.2.2.2,
    wrong_bound hpn hps a hf _ hw J,by linarith⟩

include hp in
theorem appendix_J7_calls (t J nf : ℕ) :
    let R := Fintype.card ι
    let n := sample R t
    let a := response t δ p H s
    let P := trialLaw (t := t) s F x
    (∑ u, runLaw (propose H t s) F x n J nf u *
        (calls (propose H t s) (cell H s) p (height δ) n J nf u : ℝ)) =
      (∑ i : Fin J, reachProb P a J i.val) *
        (∑ v, P v * (visitCalls (propose H t s) (cell H s) p (height δ) n v : ℝ)) +
        reachProb P a J J * (R * (nf:ℝ)) := by
  intro R n a P
  let c := visitCalls (propose H t s) (cell H s) p (height δ) n
  have h := full_cost (visitLaw_sum (propose H t s) F hp x n) a
    (wordObservationLaw_sum p x nf) c (fun _ => R*nf) J
  rw [jointExpect_eq_sum,← Finset.sum_mul,wordObservationLaw_sum,one_mul,Nat.cast_mul] at h
  exact h

end
end PaperMath.Correction
