module

public import PaperMath.Common.GraphActive
public import PaperMath.Common.GraphTrail

/-! L.1. Unique coefficients off one root per component, and explicit circuit flips in the original incidence matrix. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

/-- Delete one specified vertex from each component, including every
isolated vertex. Each row combination then has unique remaining coefficients. -/
theorem delete_component_rows (hD : Incidence D)
    (u : Components D → Fin n) (hu : ∀ c, component D (u c) = c) (y : Bits n) :
    ∃! x : Bits n, (∀ c, x (u c) = 0) ∧ D.transpose.mulVec x = D.transpose.mulVec y := by
  let f : Components D → ZMod 2 := fun c => y (u c)
  let x := y + pull D f
  have hx (c) : x (u c) = 0 := by
    change y (u c) + f (component D (u c)) = 0
    rw [hu]; exact CharTwo.add_self_eq_zero _
  have hz : D.transpose.mulVec (pull D f) = 0 := by
    change pull D f ∈ LinearMap.ker D.transpose.mulVecLin
    rw [transpose_kernel hD]
    exact ⟨f,rfl⟩
  have he : D.transpose.mulVec x = D.transpose.mulVec y := by
    unfold x
    rw [Matrix.mulVec_add,hz,add_zero]
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro z ⟨hs,he'⟩
  have hm : z-x ∈ LinearMap.ker D.transpose.mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_sub,he',he,sub_self]
  rw [transpose_kernel hD] at hm
  obtain ⟨p,hp⟩ := hm
  have hp' : p = 0 := by
    funext c
    have e := congrFun hp (u c)
    change p (component D (u c)) = z (u c) - x (u c) at e
    rw [hu,hs,hx,sub_self] at e
    exact e
  rw [hp',map_zero] at hp
  exact sub_eq_zero.mp hp.symm

/-- An edge is undetermined by the record via the flip of a single
circuit through that edge. -/
theorem circuit_flip (hb : NoBridge D) (e : Fin r) :
    ∃ S, Circuit D S ∧ e ∈ S ∧ ∀ x : Bits r,
      D.mulVec (x + ind S) = D.mulVec x ∧ (x + ind S) e ≠ x e := by
  obtain ⟨z,hz,he⟩ := hb e
  obtain ⟨S,_,hc,hS⟩ := circuit_through (D := D) (F := supp z)
    (by rw [EvenSet,ind_supp,hz]) ((mem_supp (x := z)).mpr he)
  refine ⟨S,hc,hS,fun x => ⟨?_,?_⟩⟩
  · rw [Matrix.mulVec_add,show D.mulVec (ind S) = 0 from hc.2.1,add_zero]
  · intro h
    have h' : ind S e = 0 := add_left_cancel (h.trans (add_zero (x e)).symm)
    simp [ind,PowerLocator.supportWord,hS] at h'

end
end PaperMath.Graph
