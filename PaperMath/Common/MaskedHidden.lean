module

public import PaperMath.Common.MaskedGeometry

/-! A displacement in a current kernel has a completion that preserves
the full masked record and every preceding coordinate. -/
@[expose] public section
namespace PaperMath.Masked
noncomputable section
open scoped Classical
variable {r m : ℕ} {κ : Type*} [Fintype κ]
  (H : Matrix κ (Fin r) (ZMod 2)) (P : Mask m r κ)
  (hi : LinearIndependent (ZMod 2) H.row)
include hi

theorem complete (j : Fin m) {u : Fin r → ZMod 2} (hu : u ∈ orthogonal (rowSpace H)) :
    ∃ v : Pos m r → ZMod 2, (records H P).mulVec v = 0 ∧
    (∀ t : Pos m r, t.1 < j → v t = 0) ∧ ∀ i, v (j,i) = u i := by
  have hz : coordinateEquiv (coord r j).symm u ∈
      orthogonal (stageKnowledge (rowSpace (records H P)) stage j.val) := by
    rw [knowledge H P hi,reindex,orthogonal_coordinateEquiv]
    exact ⟨u,hu,rfl⟩
  rw [A1_kernel_projection] at hz
  obtain ⟨v,⟨h0,hp⟩,hv⟩ := Submodule.mem_map.mp hz
  exact ⟨v,h0,fun t ht => hp t ht,fun i =>
    congrFun hv (show Block r j from ⟨(j,i),rfl⟩)⟩

theorem hidden (j : Fin m) (i : Fin r) {u : Fin r → ZMod 2}
    (hu : u ∈ orthogonal (rowSpace H)) (hi' : u i = 1) (x : Pos m r → ZMod 2) :
    ∃ y, (records H P).mulVec y = (records H P).mulVec x ∧
    (∀ t : Pos m r, t.1 < j → y t = x t) ∧ y (j,i) ≠ x (j,i) := by
  obtain ⟨v,hv,hp,hj⟩ := complete H P hi j hu
  refine ⟨x + v,by rw [Matrix.mulVec_add,hv,add_zero],?_,?_⟩
  · intro t ht
    rw [Pi.add_apply,hp t ht,add_zero]
  · rw [Pi.add_apply,hj,hi']
    simp

end
end PaperMath.Masked
