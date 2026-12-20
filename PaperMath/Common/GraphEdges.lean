module

public import PaperMath.Common.GraphIncidence

/-! Even edge subsets and the cardinality bound for a forest. We use injectivity on subsets, so no connectedness assumption is needed. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem ind_ne {F : Edges r} (hf : F.Nonempty) : ind F ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := hf
  have : i ∈ supp (ind F) := by rw [supp_ind]; exact hi
  rw [h,mem_supp] at this
  exact this rfl

theorem ind_injective : Function.Injective (ind (r := r)) := by
  intro F S h
  exact (supp_ind F).symm.trans ((congrArg supp h).trans (supp_ind S))

theorem ind_diff {S F : Edges r} (hs : S ⊆ F) : ind (F \ S) = ind F + ind S := by
  funext i
  by_cases h : i ∈ S
  · simp [ind,PowerLocator.supportWord,h,hs h,CharTwo.add_self_eq_zero]
  · simp [ind,PowerLocator.supportWord,h]

theorem EvenSet.diff {F S : Edges r} (hf : EvenSet D F) (hs : EvenSet D S)
    (h : S ⊆ F) : EvenSet D (F \ S) := by
  unfold EvenSet at *
  rw [ind_diff h,Matrix.mulVec_add,hf,hs,zero_add]

theorem mul_ind (D : Mat n r) (F : Edges r) : D.mulVec (ind F) = ∑ e ∈ F, D.col e := by
  funext i
  simp only [Matrix.mulVec,dotProduct,ind,PowerLocator.supportWord,mul_ite,mul_one,mul_zero,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_apply,Matrix.col_apply]

theorem point_sum (F : Edges r) : ∑ e ∈ F, point e = ind F := by
  funext i
  simp [point,Pi.single_apply,ind,PowerLocator.supportWord]

theorem boundary_subset (D : Mat n r) (x : Bits r) :
    supp (D.mulVec x) ⊆ (supp x).biUnion (fun e => supp (D.col e)) := by
  intro u hu
  rw [mem_supp,← ind_supp x,mul_ind,Finset.sum_apply] at hu
  by_contra hn
  exact hu (Finset.sum_eq_zero fun e he => by
    by_contra h
    exact hn (Finset.mem_biUnion.mpr ⟨e,he,mem_supp.mpr h⟩))

theorem boundary_weight (hD : Incidence D) (x : Bits r) : wt (D.mulVec x) ≤ 2 * wt x := by
  apply (Finset.card_le_card (boundary_subset D x)).trans
  apply Finset.card_biUnion_le.trans
  simp [hD.two,wt,Nat.mul_comm]

def Free (D : Mat n r) (F : Edges r) :=
  ∀ x, supp x ⊆ F → D.mulVec x = 0 → x = 0

theorem Free.card {F : Edges r} {U : Finset (Fin n)} (hf : Free D F)
    (hu : ∀ e ∈ F, supp (D.col e) ⊆ U) : F.card ≤ U.card := by
  have h : F.powerset.card ≤ U.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun S => supp (D.mulVec (ind S)))
    · intro S hs
      apply Finset.mem_powerset.mpr
      apply (boundary_subset D (ind S)).trans
      rw [supp_ind]
      exact Finset.biUnion_subset.mpr fun e he => hu e (Finset.mem_powerset.mp hs he)
    · intro S hs T ht hst
      have he := ResidualChecks.binarySupport_injective hst
      have ha : supp (ind S + ind T) ⊆ F := by
        apply (supp_add _ _).trans
        rw [supp_ind,supp_ind]
        exact Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht)
      apply ind_injective
      apply add_eq_zero.mp
      exact hf _ ha (by rw [Matrix.mulVec_add,he,add_self])
  rw [Finset.card_powerset,Finset.card_powerset] at h
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2:ℕ))).mp h

theorem free_of_left_inverse {F : Edges r} (P : Mat r n)
    (hp : ∀ e ∈ F, P.mulVec (D.col e) = point e) : Free D F := by
  intro x hx hk
  calc
    x = ∑ e ∈ supp x, point e := by rw [point_sum,ind_supp]
    _ = ∑ e ∈ supp x, P.mulVec (D.col e) := Finset.sum_congr rfl fun e he => (hp e (hx he)).symm
    _ = P.mulVec (D.mulVec x) := by
      have h := map_sum P.mulVecLin D.col (supp x)
      simp only [Matrix.mulVecLin_apply,← mul_ind,ind_supp] at h
      exact h.symm
    _ = 0 := by rw [hk,Matrix.mulVec_zero]

end
end PaperMath.Graph
