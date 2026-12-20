module

public import PaperMath.Common.BridgeDesign

/-! N.2. Joint selection of a public record and a policy on that record, before the world is fixed. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

/-- Choose one index (hence one complete fee profile) before the world.
Interchanging the finite minimum and the infimum does not interchange
the choice with the worst-world supremum inside each profile. -/
theorem public_pool (S : κ → Set (Profile ι)) (hne : ∀ i, (S i).Nonempty)
    (hl : ∀ i, ∀ f ∈ S i, 0 ≤ worst f) :
    optimum (⋃ i, S i) = best (fun i => optimum (S i)) := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  have ha : ∀ f ∈ ⋃ i, S i, 0 ≤ worst f := by
    intro f hf
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact hl i f hi
  apply le_antisymm
  · exact le_best fun i => inclusion ha (hne i) (Set.subset_iUnion S i)
  · refine Fees.lower ((hne j).mono (Set.subset_iUnion S j)) ?_
    intro f hf
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact (best_le _ i).trans (Fees.upper (hl i) hi)

variable {ρ : κ → Type*} {m : ℕ} (W : ∀ i, Workflow ι (ρ i) m)
    (hp : ∀ i, (W i).Matched) (hr : ∀ i, (W i).Regime)

include hp hr in
theorem public_choices :
    optimum (⋃ i, (classes (W i)).ongoing) = best (fun i => (classes (W i)).ad) ∧
    optimum (⋃ i, (classes (W i)).initial) = best (fun i => (classes (W i)).pre) ∧
    optimum (⋃ i, (classes (W i)).linear) = best (fun i => (classes (W i)).lin) := by
  have hl (i) : (classes (W i)).linear.Nonempty := by
    obtain ⟨f,hf,_⟩ := (witnesses (W i) (hp i) (hr i)).2
    exact ⟨f,hf⟩
  have hi i := (hl i).mono (classes (W i)).linear_initial
  have hn (i) (f) (hf : f ∈ (classes (W i)).ongoing) : 0 ≤ worst f := by
    obtain ⟨D⟩ := (presented (W i)).ongoing f hf
    exact (mul_pos (mul_pos small_pos (W i).γpos) (W i).phi_pos).le.trans
      (D.lower (hp i).1 (hr i))
  refine ⟨public_pool _ (fun i => (hi i).mono (classes (W i)).initial_ongoing) hn,
    public_pool _ hi (fun i f h => hn i f ((classes (W i)).initial_ongoing h)),
    public_pool _ hl ?_⟩
  exact fun i f h => hn i f ((classes (W i)).initial_ongoing ((classes (W i)).linear_initial h))

end
end PaperMath.Bridge
