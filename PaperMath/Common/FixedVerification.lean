module

public import PaperMath.Common.C2AttemptCost

/-! C.1 for a specified common certificate mass, used with the uniform
edge certificate in L.6. The selected dyadic law retains the mass
of the given certificate at every root. -/
@[expose] public section
namespace PaperMath.FixedMass
noncomputable section
open scoped Classical
open CandidateVerifier BSC FiniteProductLaw
variable {ι : Type*} [Fintype ι] {T : ℝ}

structure Family (D : Set (ι → ZMod 2)) (p : ι → ℝ) (H : ℕ) (T : ℝ) where
  q : (ι → ZMod 2) → ι → ℝ
  q_nonneg : ∀ z i, 0 ≤ q z i
  q_sum : ∀ z, ∑ i, q z i = 1
  dyadic : ∀ z i, ∃ k : ℕ, q z i = (k : ℝ)/(2:ℝ)^Nat.clog 2 (2*Fintype.card ι^2)
  one_le : 1 ≤ T
  guarantees : ∀ z ∈ D, Guarantees (q z) p z D T H

theorem family_exists {D : Set (ι → ZMod 2)} (hD : ¬ D.Subsingleton)
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (H : ℕ) (hH : 1 ≤ H)
    {a : ι → ℝ} (ha : ∀ z ∈ D, IsCertificate z D a) (hc : ∀ i, a i ≤ 1)
    (he : certificateMass a = T) : Nonempty (Family D p H T) := by
  subst T
  obtain ⟨z₀,hz₀⟩ := (Set.not_subsingleton_iff.mp hD).nonempty
  have ht := (appendix_C1 hz₀ hD (ha _ hz₀) hc p hp H hH).1
  choose q hn hs hd hg using fun z hz =>
    (appendix_C1 hz hD (ha z hz) hc p hp H hH).2.2
  let root : (ι → ZMod 2) → D := fun z => if h : z ∈ D then ⟨z,h⟩ else ⟨z₀,hz₀⟩
  refine ⟨⟨fun z => q (root z).val (root z).property,fun z => hn _ _,
    fun z => hs _ _,fun z => hd _ _,ht,?_⟩⟩
  intro z hz
  have hr : (root z).val = z := by simp [root,hz]
  have hh := hg (root z).val (root z).property
  conv at hh => arg 3; rw [hr]
  exact hh

abbrev Check (ι : Type*) (T : ℝ) (H : ℕ) :=
  Fin (verificationTrials T H) → Trial ι (verificationTrials T H)

def verificationLaw {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (x z : ι → ZMod 2) (w : Check ι T H) : ℝ :=
  weight (trialLaw (F.q z) p x z (verificationTrials T H)) w

theorem verificationLaw_nonneg {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) (w : Check ι T H) : 0 ≤ verificationLaw F x z w :=
  weight_nonneg (trialLaw_nonneg (F.q z) p (F.q_nonneg z) hp x z _) w

theorem verificationLaw_sum {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    (x z : ι → ZMod 2) : ∑ w, verificationLaw F x z w = 1 :=
  weight_sum (trialLaw_sum (F.q z) p (F.q_sum z) hp x z _) _

theorem verification_expected_calls_le {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : Family D p H T) (hH : 1 ≤ H) (x z : ι → ZMod 2) (hz : z ∈ D) :
    expect (trialLaw (F.q z) p x z (verificationTrials T H))
      (verifierCalls p (verificationTrials T H)) ≤ (3 * 2 ^ 28 : ℝ) * T * (H : ℝ) := by
  have ht := F.one_le
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hu : 1 ≤ T*(H:ℝ) := by nlinarith
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + T*(H:ℝ))
  have hm := (F.guarantees z hz).expected_calls x
  linarith

end
end PaperMath.FixedMass
