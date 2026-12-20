module

public import PaperMath.Common.BridgeArrangements
public import PaperMath.Common.RetainedTower

/-! B.20–B.21. The retained event equals the actual short, successful, sufficiently likely pairs up to a null set. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol MeasureTheory Filter Observation Observation.Experiment SignatureCounting Interactive RetainedAccounting
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

namespace Selection

variable (x : ι → ZMod 2) (ℓ : ℕ) (C : X.Ledger)

theorem unique_word {s t : Word} {z : Sample A E ι}
    (hs : z ∈ X.signed x (m-1) s) (ht : z ∈ X.signed x (m-1) t) : s = t := by
  by_contra h
  exact Set.disjoint_left.mp (X.signed_disjoint x (m-1) h) hs ht

theorem actual_word (hm : 0 < m) :
    ∀ᵐ z ∂X.μ, ∀ s, z ∈ X.signed x (m-1) s →
      (s ∈ shortWords ℓ m ↔ C.paid x z ≤ ℓ) := by
  filter_upwards [C.successful_word x hm] with z hz
  intro s hs
  obtain ⟨t,ht,hz'⟩ := hz (X.signed_subset x _ _ hs)
  have hst := unique_word X x hs hz'
  subst t
  constructor
  · intro h
    obtain ⟨n,hn,hw⟩ := Finset.mem_biUnion.mp h
    have h₁ := Arrangements.length_words _ _ _ hw
    have h₂ := Arrangements.length_words _ _ _ ht
    rw [Finset.mem_range] at hn
    omega
  · intro h
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le h),ht⟩

/-- The retention rule on the actual successful execution. Failures do
not contribute any ordinary signature. -/
def actual : Set (Sample A E ι) :=
  {z | z ∈ X.G x (m-1) ∧ C.paid x z ≤ ℓ ∧
    ∃ s, z ∈ X.signed x (m-1) s ∧ threshold (countBound ℓ m) ≤ X.q x s}

theorem appendix_B20 (hm : 0 < m) : X.kept ℓ x =ᵐ[X.μ] actual X x ℓ C := by
  filter_upwards [actual_word X x ℓ C hm] with z hz
  apply propext
  change z ∈ X.kept ℓ x ↔ z ∈ actual X x ℓ C
  rw [kept,Set.mem_iUnion]
  constructor
  · rintro ⟨s,hs⟩
    have h := X.atom_subset ℓ x s hs
    refine ⟨X.signed_subset _ _ _ h,(hz _ h).mp s.property,s.val,h,?_⟩
    unfold atom at hs
    split at hs
    · assumption
    · contradiction
  · rintro ⟨_,hl,s,hs,hq⟩
    refine ⟨⟨s,(hz _ hs).mpr hl⟩,?_⟩
    simpa only [atom,ite_eq_left hq] using hs

theorem uniform_mass (hm : 0 < m) :
    eventMass (X.retained ℓ) =
      (∑ q, X.μ.real (actual X q ℓ C)) / (Fintype.card (ι → ZMod 2) : ℝ) := by
  rw [Experiment.retained,Pairs.joint_mass]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [← X.kept_mass]
  exact congrArg ENNReal.toReal (measure_congr (appendix_B20 X q ℓ C hm))

end Selection

end
end PaperMath.Bridge
