module

public import PaperMath.Common.GraphBlock
public import PaperMath.Appendix.L2

/-! L.4. Kernel completion with zero past using the projection equality of A.1. It applies to arbitrary previous bits, including an unconstrained calibration column. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {m : ℕ}

theorem System.complete (T : System m r) (j : Fin (m+1))
    {u : Calibration.Block r j → ZMod 2} (hu : u ∈ orthogonal (T.spaces j)) :
    ∃ v : World m r → ZMod 2, T.records.mulVec v = 0 ∧
      (∀ i, (time m r i).val < j.val → v i = 0) ∧
      currentRestriction (time m r) j.val v = u := by
  rw [← T.knowledge,A1_kernel_projection] at hu
  obtain ⟨v,⟨hv,hp⟩,he⟩ := Submodule.mem_map.mp hu
  exact ⟨v,hv,fun i hi => hp i hi,he⟩

theorem System.flip (T : System m r) (h : ∀ j, NoBridge (T.Q j)) (i : World m r) :
    ∃ v : World m r → ZMod 2, T.records.mulVec v = 0 ∧
      (∀ l, time m r l < time m r i → v l = 0) ∧ v i ≠ 0 := by
  cases i with
  | inl u =>
    have ho : (1 : Calibration.Block r (0 : Fin (m+1)) → ZMod 2) ∈
        orthogonal (T.spaces 0) := by rw [T.zero,orthogonal_bot]; exact Submodule.mem_top
    obtain ⟨v,hv,hp,he⟩ := T.complete 0 ho
    have hv' : v (.inl u) = 1 := congrFun he (⟨.inl u,rfl⟩ : Calibration.Block r (0 : Fin (m+1)))
    exact ⟨v,hv,hp,by rw [hv']; exact one_ne_zero⟩
  | inr p =>
    obtain ⟨j,e⟩ := p
    obtain ⟨x,hx,he⟩ := h j e
    have hx' : x ∈ orthogonal (rowSpace (T.Q j)) := by rw [orthogonal_rowSpace]; exact hx
    have ho : coordinateEquiv (Calibration.coord r j).symm x ∈ orthogonal (T.spaces j.succ) := by
      rw [T.succ,Calibration.reindex,orthogonal_coordinateEquiv]
      exact ⟨x,hx',rfl⟩
    obtain ⟨v,hv,hp,hv'⟩ := T.complete j.succ ho
    have he' : v (.inr (j,e)) = x e :=
      congrFun hv' (⟨.inr (j,e),rfl⟩ : Calibration.Block r j.succ)
    exact ⟨v,hv,hp,by rwa [he']⟩

theorem System.unknown (T : System m r) (h : ∀ j, NoBridge (T.Q j))
    (x : World m r → ZMod 2) (i : World m r) :
    ∃ y, T.records.mulVec y = T.records.mulVec x ∧
      (∀ l, time m r l < time m r i → y l = x l) ∧ y i ≠ x i := by
  obtain ⟨v,hv,hp,hi⟩ := T.flip h i
  refine ⟨x+v,by rw [Matrix.mulVec_add,hv,add_zero],?_,?_⟩
  · intro l hl
    rw [Pi.add_apply,hp l hl,add_zero]
  · exact fun he => hi (add_left_cancel (he.trans (add_zero (x i)).symm))

structure Family (m r : ℕ) where
  positive : 1 ≤ m
  vertices : Fin m → ℕ
  girth : Fin m → ℕ
  graph : ∀ j, Mat (vertices j) r
  high : ∀ j, HighGirth (graph j) (girth j)
  basis : ∀ j, RowBasis (graph j)
  past : ∀ j, Matrix (Fin (basis j).rows) (World m r) (ZMod 2)

def Family.record (F : Family m r) : System m r where
  rows j := (F.basis j).rows
  Q j := (F.basis j).Q
  independent j := (F.basis j).independent
  mask := F.past

theorem Family.unknown (F : Family m r) (x : World m r → ZMod 2) (i : World m r) :
    ∃ y, F.record.records.mulVec y = F.record.records.mulVec x ∧
      (∀ l, time m r l < time m r i → y l = x l) ∧ y i ≠ x i :=
  F.record.unknown (fun j => (F.basis j).hidden (F.high j).2.1.2.2.1) x i

abbrev Family.Checks (F : Family m r) := ∀ j, Boundary (F.graph j) (F.girth j)

theorem Family.checks (F : Family m r) : Nonempty F.Checks := by
  have h (j : Fin m) : Nonempty (Boundary (F.graph j) (F.girth j)) := by
    obtain ⟨_,P,_⟩ := boundary_basis (F.high j).2.1.1.1 (F.high j).2.1.2.2.2.2
    exact ⟨P⟩
  exact ⟨fun j => Classical.choice (h j)⟩

end
end PaperMath.Graph
