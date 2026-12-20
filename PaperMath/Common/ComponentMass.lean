module

public import PaperMath.Common.ComponentKernel

/-! Equation N.16. Summing the constraints for disjoint component
indicators gives the exact lower bound. One chosen vertex per component
attains it, with no restriction on the component sizes. -/
@[expose] public section
namespace PaperMath.Relational.Components
noncomputable section
open scoped Classical
variable {r q : ℕ} {E : Type*} (T : Components r q E)

theorem support_marker (k : Fin q) :
    differingCoordinates 0 (T.marker k) = Finset.univ.filter (fun i => T.part i = k) := by
  ext i
  by_cases hi : T.part i = k <;> simp [differingCoordinates,marker_apply,hi]

theorem lower {b : Fin r → ℝ} (hb : IsCertificate 0
    (orthogonal (rowSpace T.Q) : Set (Fin r → ZMod 2)) b) :
    (q:ℝ) ≤ certificateMass b := by
  have ht (k : Fin q) : 1 ≤ ∑ i : Fin r with T.part i = k, b i := by
    rw [← T.support_marker]
    exact hb.2 _ (T.marker_mem k) (T.marker_ne k)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => ht k)
  rw [Finset.sum_fiberwise] at hh
  simpa [certificateMass] using hh

def pins := Finset.univ.image T.anchor

def weight (i : Fin r) : ℝ := if i ∈ T.pins then 1 else 0

theorem mass : certificateMass T.weight = (q:ℝ) := by
  simp [certificateMass,weight,pins,Finset.card_image_of_injective _ T.anchor_inj]

theorem certificate : IsCertificate 0
    (orthogonal (rowSpace T.Q) : Set (Fin r → ZMod 2)) T.weight := by
  have hb (i) : 0 ≤ T.weight i := by unfold weight; split <;> norm_num
  refine ⟨hb,?_⟩
  intro x hx hne
  rw [SetLike.mem_coe,orthogonal_rowSpace] at hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let k := T.part i
  have h : T.anchor k ∈ differingCoordinates 0 x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [T.same hx (show T.part (T.anchor k) = T.part i from T.anchor_spec k)]
    exact Ne.symm hi
  have ht : T.anchor k ∈ T.pins := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  exact (show (1:ℝ) = T.weight (T.anchor k) by simp [weight,ht]).le.trans
    (Finset.single_le_sum (fun i _ => hb i) h)

theorem appendix_N16 : Masked.residual T.Q = (q:ℝ) :=
  le_antisymm ((tau_le_certificate T.certificate).trans_eq T.mass)
    (T.lower (optimalCertificate_spec _ _).1)

end
end PaperMath.Relational.Components
