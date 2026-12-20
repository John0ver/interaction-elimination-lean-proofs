module

public import PaperMath.Common.RoundedRoot
public import PaperMath.Common.TranslateMaxCover

/-! F.7. One rational certificate per original root. A single shift depending only on the received index and offset works for every candidate in the decoded cell. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- Fix one optimum at every original root before receiving a label or
an offset. No recomputation on a decoder cell is assumed. -/
def table (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) : ι → ℚ :=
  Classical.choose (exact_optimum x C)

theorem table_spec (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    IsCertificate x C (fun i => (table C x i : ℝ)) ∧
      certificateMass (fun i => (table C x i : ℝ)) = tau x C := by
  have h := Classical.choose_spec (exact_optimum x C)
  exact ⟨h.1.1,h.2.1⟩

def Shifted (C E : Set (ι → ZMod 2)) : Prop :=
  ∃ a : ι → ZMod 2, ∀ z ∈ E, z - a ∈ uniformGoodRoots C ∧
    IsCertificate z E (fun i => (table C (z-a) i : ℝ)) ∧
    certificateMass (fun i => (table C (z-a) i : ℝ)) ≤ 2 * meanCertificate C

theorem shifted_of_subset {C E : Set (ι → ZMod 2)} (a : ι → ZMod 2)
    (h : ∀ z ∈ E, z - a ∈ uniformGoodRoots C) : Shifted C E := by
  have hsub : E ⊆ (fun x => x + a) '' C :=
    fun z hz => ⟨z-a,(h z hz).1,sub_add_cancel _ _⟩
  refine ⟨a,fun z hz => ⟨h z hz,?_,(table_spec C (z-a)).2.trans_le (h z hz).2⟩⟩
  have ht := (certificate_translate_iff (z-a) a C _).mpr (table_spec C (z-a)).1
  rw [sub_add_cancel] at ht
  exact ht.mono hsub

theorem Shifted.bound {C E : Set (ι → ZMod 2)} (h : Shifted C E) (z) (hz : z ∈ E) :
    tau z E ≤ 2 * meanCertificate C := by
  obtain ⟨a,ha⟩ := h
  exact (tau_le_certificate (ha z hz).2.1).trans (ha z hz).2.2

theorem shifted_first {κ : Type*} [Fintype κ] {n : ℕ}
    (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (hq : Function.Surjective Q)
    {C : Set (ι → ZMod 2)} (hc : Saturated C (LinearMap.ker Q))
    (v : Fin n → (κ → ZMod 2))
    (hv : ∀ t, ∃ i : Fin n, t - v i ∈ (Q '' uniformGoodRoots C).toFinset)
    (j : Fin n) (d : κ → ZMod 2) :
    ∃ a, Q a = v j - d ∧
      ∀ z ∈ offsetDecodedCell Q (firstCoverIndex (Q '' uniformGoodRoots C).toFinset v hv) j d,
        z - a ∈ uniformGoodRoots C := by
  obtain ⟨a,ha⟩ := hq (v j - d)
  refine ⟨a,ha,?_⟩
  intro z hz
  let D := (Q '' uniformGoodRoots C).toFinset
  have hm := firstCoverIndex_mem D v hv (Q z + d)
  change firstCoverIndex D v hv (Q z + d) = j at hz
  rw [hz] at hm
  have he : Q (z-a) = Q z + d - v j := by rw [map_sub,ha]; abel
  rw [← saturated_preimage_image Q (uniformGoodRoots_saturated hc)]
  exact Set.mem_preimage.mpr (he.symm ▸ (show Q z + d - v j ∈ Q '' uniformGoodRoots C from
    Set.mem_toFinset.mp hm))

end
end PaperMath.RationalVertex
