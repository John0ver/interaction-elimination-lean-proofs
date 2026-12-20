module

public import PaperMath.Common.CoordinateCells
public import PaperMath.Common.MissingFees
public import PaperMath.Common.MaskedGeometry

/-! Coordinate revelation for I.1, F.2, F.3 and 4.4. These facts
are invariant under a change of basis of the revealed coordinates. -/
@[expose] public section
namespace PaperMath.CoordinateRecord
noncomputable section
open Observation Masked
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m r : ℕ}

theorem known_tau :
    tau 0 (orthogonal (knownCoordinateSpace (ι := ι) (κ := κ)) :
      Set ((ι ⊕ κ) → ZMod 2)) = (Fintype.card κ:ℝ) := by
  have he : (orthogonal (knownCoordinateSpace (ι := ι) (κ := κ)) : Set ((ι ⊕ κ) → ZMod 2)) =
      coordinateCylinder (κ := κ) ({0} : Set (ι → ZMod 2)) := by
    ext x
    rw [SetLike.mem_coe,mem_orthogonal_knownCoordinateSpace]
    change (∀ i, x (Sum.inl i) = 0) ↔ x ∘ Sum.inl = 0
    exact ⟨fun h => funext h,fun h => congrFun h⟩
  rw [he,tau_coordinateCylinder (by exact rfl : (0 : (ι ⊕ κ) → ZMod 2) ∈
    coordinateCylinder (κ := κ) ({0} : Set (ι → ZMod 2)))]
  change _ + tau (0 : ι → ZMod 2) {0} = _
  rw [tau_singleton,add_zero]

theorem coordinate_tau (s : Set ι) :
    tau 0 (orthogonal (coordinateSpace s) : Set (ι → ZMod 2)) =
      ((Fintype.card ι - Fintype.card s:ℕ):ℝ) := by
  rw [coordinateSpace_eq_map,orthogonal_coordinateEquiv]
  let W := knownCoordinateSpace (ι := s) (κ := (sᶜ : Set ι))
  change tau 0 (coordinateEquiv (Equiv.Set.sumCompl s) ''
    (orthogonal W : Set ((s ⊕ (sᶜ : Set ι)) → ZMod 2))) = _
  have h := tau_coordinateEquiv (Equiv.Set.sumCompl s) 0
    (orthogonal W : Set ((s ⊕ (sᶜ : Set ι)) → ZMod 2))
  rw [map_zero] at h
  rw [h]
  unfold W
  rw [known_tau,Fintype.card_compl_set]

def revelation (S : Finset ι) : Matrix S ι (ZMod 2) :=
  fun a => Pi.single a.val 1

omit [Fintype ι] in
theorem row_eq (S : Finset ι) :
    rowSpace (revelation S) = coordinateSpace (S : Set ι) := rfl

theorem reveal (S : Finset ι) (x : ι → ZMod 2) (a : S) :
    (revelation S).mulVec x a = x a.val := by
  change dotProduct (Pi.single a.val (1:ZMod 2)) x = _
  simp

omit [Fintype ι] in
theorem independent (S : Finset ι) : LinearIndependent (ZMod 2) (revelation S).row := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have ht := congrFun h i.val
  rw [Finset.sum_apply,Finset.sum_eq_single i] at ht
  · simpa [Matrix.row,revelation] using ht
  · intro j _ hj
    have hn : i.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
    simp [Matrix.row,revelation,Pi.single_eq_of_ne hn]
  · simp

theorem rank (S : Finset ι) : (revelation S).rank = S.card := by
  rw [(independent S).rank_matrix,Fintype.card_coe]

omit [Fintype κ] in
theorem reads {S : Finset ι} {H : Matrix κ ι (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set ι)) : ReadsOnly H S := by
  intro x y h
  have hx : (revelation S).mulVec x = (revelation S).mulVec y :=
    funext fun a => by rw [reveal,reveal]; exact h a.val a.property
  have hk : x - y ∈ LinearMap.ker (revelation S).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_sub,hx,sub_self]
  rw [← orthogonal_rowSpace,row_eq,← he,orthogonal_rowSpace,LinearMap.mem_ker,
    Matrix.mulVecLin_apply,Matrix.mulVec_sub,sub_eq_zero] at hk
  exact hk

theorem rank_of_span {S : Finset ι} {H : Matrix κ ι (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set ι)) : H.rank = S.card := by
  apply H.rank_eq_finrank_span_row.trans
  change Module.finrank (ZMod 2) (rowSpace H) = _
  rw [he,finrank_coordinateSpace]
  simp

def repeated (m : ℕ) (S : Finset (Fin r)) : Finset (Pos m r) := Finset.univ ×ˢ S

theorem repeated_card (m : ℕ) (S : Finset (Fin r)) :
    (repeated m S).card = m*S.card := by simp [repeated]

omit [Fintype κ] in
theorem repeated_reads {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set (Fin r))) :
    ReadsOnly (records H (0 : Mask m r κ)) (repeated m S) := by
  intro x y hp
  funext t
  have heq (z : Pos m r → ZMod 2) :
      (records H (0 : Mask m r κ)).mulVec z t = H.mulVec (fun a => z (t.1,a)) t.2 := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,records,ite_mul]
  rw [heq,heq]
  exact congrFun (reads he _ _ fun a ha => hp _ (by simp [repeated,ha])) _

theorem repeated_values {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hi : LinearIndependent (ZMod 2) H.row) (P : Mask m r κ) :
    workflowTker (records H P) stage = (m:ℝ) * ((r-S.card:ℕ):ℝ) ∧
    workflowPhi (records H P) stage = (m:ℝ) *
      (((r-S.card:ℕ):ℝ) + geometricF (⊤ : Submodule (ZMod 2) (Fin S.card → ZMod 2))) := by
  rw [residual_eq H P hi,phi_eq H P hi,Masked.residual,he,coordinate_tau,proposition_4_2]
  simp
  exact Or.inl (geometricF_top_equiv (Fintype.equivOfCardEq (by simp)))

omit [Fintype κ] in
theorem unmasked (H : Matrix κ (Fin r) (ZMod 2))
    (x : Pos m r → ZMod 2) (t : Rows m κ) :
    (records H (0 : Mask m r κ)).mulVec x t = H.mulVec (fun a => x (t.1,a)) t.2 := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,records,ite_mul]

omit [Fintype κ] in
theorem unmasked_kernel (H : Matrix κ (Fin r) (ZMod 2)) (x : Pos m r → ZMod 2) :
    x ∈ LinearMap.ker (records H (0 : Mask m r κ)).mulVecLin ↔
    ∀ a, (fun b => x (a,b)) ∈ orthogonal (rowSpace H) := by
  rw [orthogonal_rowSpace]
  constructor
  · intro hx a
    ext k
    exact (unmasked H x ⟨a,k⟩).symm.trans (congrFun (LinearMap.mem_ker.mp hx) ⟨a,k⟩)
  · intro hx
    ext t
    exact (unmasked H x t).trans (congrFun (LinearMap.mem_ker.mp (hx t.1)) t.2)

omit [Fintype κ] in
theorem unmasked_span {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set (Fin r))) :
    rowSpace (records H (0 : Mask m r κ)) =
      rowSpace (records (revelation S) (0 : Mask m r S)) := by
  rw [← orthogonal_orthogonal (rowSpace (records H (0 : Mask m r κ))),
    ← orthogonal_orthogonal (rowSpace (records (revelation S) (0 : Mask m r S))),
    orthogonal_rowSpace,orthogonal_rowSpace]
  congr 1
  ext x
  rw [unmasked_kernel,unmasked_kernel,he,row_eq]

omit [Fintype κ] in
theorem unmasked_residual {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}
    (he : rowSpace H = coordinateSpace (S : Set (Fin r))) :
    workflowTker (records H (0 : Mask m r κ)) stage = (m:ℝ) * ((r-S.card:ℕ):ℝ) := by
  have hv := (repeated_values (row_eq S) (independent S) (0 : Mask m r S)).1
  unfold workflowTker at hv ⊢
  rwa [unmasked_span he]

end
end PaperMath.CoordinateRecord
