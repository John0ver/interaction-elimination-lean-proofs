module

public import PaperMath.Common.GraphBoundary

/-! L.31. A fixed minimum-weight decoder. Equal weights are resolved by the lexicographic order on the lists of binary digits. The correction uses only the received syndrome and the majority word. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {b : ℕ}

def digits (x : Bits r) : List ℕ := List.ofFn (fun i => (x i).val)

def First (H : Mat b r) (s : Bits b) (x : Bits r) : Prop :=
  H.mulVec x = s ∧ ∀ y, H.mulVec y = s →
    wt x ≤ wt y ∧ (wt x = wt y → digits x ≤ digits y)

theorem first_exists (H : Mat b r) (s : Bits b) (h : ∃ z, H.mulVec z = s) :
    ∃ x, First H s x := by
  let S := Finset.univ.filter fun z => H.mulVec z = s
  have he (z) : z ∈ S ↔ H.mulVec z = s := by simp [S]
  obtain ⟨z,hz⟩ := h
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image S wt ⟨z,(he _).mpr hz⟩
  let T := S.filter fun x => wt x = wt u
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image T digits
    ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hs,hw⟩ := Finset.mem_filter.mp hx
  refine ⟨x,(he x).mp hs,?_⟩
  intro y hy
  have hys := (he y).mpr hy
  exact ⟨hw.le.trans (hm y hys),fun hyw =>
    hmin y (Finset.mem_filter.mpr ⟨hys,hyw.symm.trans hw⟩)⟩

def nearest (H : Mat b r) (s : Bits b) : Bits r :=
  if h : ∃ z, H.mulVec z = s then (first_exists H s h).choose else 0

theorem nearest_spec (H : Mat b r) (e : Bits r) :
    First H (H.mulVec e) (nearest H (H.mulVec e)) := by
  have h : ∃ z, H.mulVec z = H.mulVec e := ⟨e,rfl⟩
  rw [nearest,dite_eq_left h]
  exact (first_exists H _ h).choose_spec

def adjust (H : Mat b r) (s : Bits b) (y : Bits r) : Bits r :=
  y + nearest H (H.mulVec y + s)

theorem adjust_mem (H : Mat b r) (x y : Bits r) :
    adjust H (H.mulVec x) y ∈ Correction.cell H (H.mulVec x) := by
  change H.mulVec (adjust H (H.mulVec x) y) = _
  have hs := (nearest_spec H (y+x)).1
  rw [Matrix.mulVec_add] at hs
  rw [adjust,Matrix.mulVec_add,hs,← add_assoc,add_self,zero_add]

theorem adjust_correct (H : Mat b r) (x e : Bits r) :
    adjust H (H.mulVec x) (x+e) = x ↔ nearest H (H.mulVec e) = e := by
  rw [adjust,Matrix.mulVec_add,add_comm (H.mulVec x),add_assoc (H.mulVec e),add_self,add_zero,
    add_assoc,add_eq_left,add_eq_zero,eq_comm]

end
end PaperMath.Graph
