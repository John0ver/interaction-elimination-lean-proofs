module

public import PaperMath.Common.MaskedRecords

/-! N.13. Descending through the last active row group identifies the entire stage space for every past mask. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open scoped Classical
open Masked


namespace Prefix
variable {m r : ℕ} {κ : Type*} [Fintype κ]
  (Q : Matrix κ (Fin r) (ZMod 2)) (P : Mask m r κ)
  (hi : LinearIndependent (ZMod 2) Q.row)

include hi in
/-- In any linear combination supported through j, every coefficient
from a later block vanishes. Use the last nonzero coefficient group. -/
theorem descending (j : Fin m) (a : Rows m κ → ZMod 2)
    (hp : (∑ t, a t • (records Q P).row t) ∈ prefixSupport stage (j.val+1)) :
    ∀ l : Fin m, j < l → ∀ i, a ⟨l,i⟩ = 0 := by
  intro l hl i
  by_contra hn
  let active := Finset.univ.filter fun k : Fin m => ∃ u, a ⟨k,u⟩ ≠ 0
  have hmem : l ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hn⟩
  have hne : active.Nonempty := ⟨l,hmem⟩
  let last := active.max' hne
  have hj : j < last := lt_of_lt_of_le hl (Finset.le_max' active l hmem)
  have hlast : ∃ u, a ⟨last,u⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem active hne)).2
  have after (k : Fin m) (hk : last < k) (u : κ) : a ⟨k,u⟩ = 0 := by
    by_contra h
    exact (not_le_of_gt hk) (Finset.le_max' active k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,h⟩))
  have h := LinearStageLessons.restriction_of_earlier_support stage hj hp
  simp only [map_sum,map_smul,Fintype.sum_sigma] at h
  have hother (k : Fin m) (_ : k ∈ Finset.univ) (hne : k ≠ last) :
      (∑ u : κ, a ⟨k,u⟩ • currentRestriction stage last.val ((records Q P).row ⟨k,u⟩)) = 0 := by
    rcases lt_or_gt_of_ne hne with hk | hk
    · simp only [LinearStageLessons.restriction_of_earlier_support stage hk (supported Q P k _),
        smul_zero,Finset.sum_const_zero]
    · simp only [after k hk,zero_smul,Finset.sum_const_zero]
  rw [Finset.sum_eq_single last hother (by simp)] at h
  simp only [restriction] at h
  obtain ⟨k,hk⟩ := hlast
  exact hk (Fintype.linearIndependent_iff.mp (current_independent Q hi last)
    (fun u => a ⟨last,u⟩) h k)

include hi in
theorem stage_space (j : Fin m) :
    stageKnowledge (rowSpace (records Q P)) stage j.val = rowSpace (current Q j) := by
  refine le_antisymm ?_ (contained Q P j)
  rintro x ⟨v,⟨hv,hp⟩,rfl⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  rw [← ha] at hp ⊢
  have after := descending Q P hi j a hp
  simp only [map_sum,map_smul,Fintype.sum_sigma]
  have hother (k : Fin m) (_ : k ∈ Finset.univ) (hne : k ≠ j) :
      (∑ u : κ, a ⟨k,u⟩ • currentRestriction stage j.val ((records Q P).row ⟨k,u⟩)) = 0 := by
    rcases lt_or_gt_of_ne hne with hk | hk
    · simp only [LinearStageLessons.restriction_of_earlier_support stage hk (supported Q P k _),
        smul_zero,Finset.sum_const_zero]
    · simp only [after k hk,zero_smul,Finset.sum_const_zero]
  rw [Finset.sum_eq_single j hother (by simp)]
  simp only [restriction]
  exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mpr
    ⟨fun u => a ⟨j,u⟩,rfl⟩

end Prefix

end
end PaperMath.Relational
