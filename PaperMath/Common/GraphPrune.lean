module

public import PaperMath.Common.GraphCycles

/-! L.7. Simultaneous deletion. Hit every short circuit with one edge, then remove exactly the bridges of the remaining graph. The latter form a forest of size at most n−1 by the even parity of the image. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


theorem point_total (u : Fin n) : ∑ i, point u i = 1 := by
  simp [point,Pi.single_apply]

theorem Multi.total (hm : Multi D) (S : Edges r) : ∑ i, D.mulVec (ind S) i = 0 := by
  simp only [mul_ind,Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨u,v,h⟩ := hm e
  rw [show D.col e = _ from h]
  simp only [Pi.add_apply,Finset.sum_add_distrib,point_total,CharTwo.add_self_eq_zero]

theorem Free.strict (hm : Multi D) (hn : 0 < n) {F : Edges r} (hf : Free D F) : F.card < n := by
  let u : Fin n := ⟨0,hn⟩
  let f : Edges r → Edges n := fun S => supp (D.mulVec (ind S))
  have hi : Set.InjOn f (F.powerset : Set (Edges r)) := by
    intro S hs T ht hst
    have he : D.mulVec (ind S) = D.mulVec (ind T) :=
      ResidualChecks.binarySupport_injective hst
    have ha : supp (ind S + ind T) ⊆ F := by
      apply (supp_add _ _).trans
      rw [supp_ind,supp_ind]
      exact Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht)
    exact ind_injective (add_eq_zero.mp (hf _ ha (by rw [Matrix.mulVec_add,he,add_self])))
  have hs : F.powerset.image f ⊂ (Finset.univ : Edges n).powerset := by
    constructor
    · exact fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    intro h
    obtain ⟨S,_,he⟩ := Finset.mem_image.mp
      (h (Finset.mem_powerset.mpr (Finset.subset_univ ({u} : Edges n))))
    have he' : D.mulVec (ind S) = point u :=
      ResidualChecks.binarySupport_injective (he.trans (supp_point u).symm)
    have hz := hm.total S
    rw [he',point_total] at hz
    exact one_ne_zero hz
  have h := Finset.card_lt_card hs
  rw [Finset.card_image_iff.mpr hi,Finset.card_powerset,Finset.card_powerset,
    Finset.card_univ,Fintype.card_fin] at h
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

def LongEdges (D : Mat n r) (k : ℕ) (F : Edges r) : Prop :=
  ∀ S ⊆ F, S.Nonempty → EvenSet D S → k < S.card

theorem hit_short (D : Mat n r) (k : ℕ) :
    ∃ F : Edges r, LongEdges D k F ∧ r ≤ F.card + (short D k).card := by
  let choose : {S // S ∈ short D k} → Fin r :=
    fun S => (mem_short.mp S.property).1.1.choose
  let R := (short D k).attach.image choose
  refine ⟨Finset.univ \ R,?_,?_⟩
  · intro S hS hn he
    obtain ⟨T,ht,hc⟩ := even_subset hn he
    by_contra! h
    have hm : T ∈ short D k := mem_short.mpr ⟨hc,(Finset.card_le_card ht).trans h⟩
    let a : {S // S ∈ short D k} := ⟨T,hm⟩
    have ha : choose a ∈ T := (mem_short.mp hm).1.1.choose_spec
    have hr : choose a ∈ R := Finset.mem_image_of_mem _ (Finset.mem_attach _ a)
    exact (Finset.mem_sdiff.mp (hS (ht ha))).2 hr
  · have hr : R.card ≤ (short D k).card :=
      Finset.card_image_le.trans_eq Finset.card_attach
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega

def cyclicEdges (D : Mat n r) (F : Edges r) :=
  F.filter fun e => ∃ S ⊆ F, Circuit D S ∧ e ∈ S

theorem cyclic_sub (D : Mat n r) (F : Edges r) : cyclicEdges D F ⊆ F :=
  Finset.filter_subset _ _

theorem cyclic_witness {F : Edges r} {e : Fin r} (he : e ∈ cyclicEdges D F) :
    ∃ S ⊆ cyclicEdges D F, Circuit D S ∧ e ∈ S := by
  obtain ⟨_,S,hs,hc,he'⟩ := Finset.mem_filter.mp he
  exact ⟨S,fun _ h => Finset.mem_filter.mpr ⟨hs h,S,hs,hc,h⟩,hc,he'⟩

theorem bridges_free (D : Mat n r) (F : Edges r) : Free D (F \ cyclicEdges D F) := by
  intro x hx hz
  by_contra h
  obtain ⟨e,he⟩ := Finset.card_pos.mp (wt_pos h)
  have hv : EvenSet D (supp x) := by rw [EvenSet,ind_supp,hz]
  obtain ⟨S,hs,hc,he'⟩ := circuit_through hv he
  have hf : supp x ⊆ F := hx.trans Finset.sdiff_subset
  exact (Finset.mem_sdiff.mp (hx he)).2
    (Finset.mem_filter.mpr ⟨hf he,S,hs.trans hf,hc,he'⟩)

theorem prune (hm : Multi D) (hn : 0 < n) (k : ℕ) :
    ∃ E : Edges r, LongEdges D k E ∧
      (∀ e ∈ E, ∃ S ⊆ E, Circuit D S ∧ e ∈ S) ∧
      r ≤ E.card + (short D k).card + (n-1) := by
  obtain ⟨F,hf,hr⟩ := hit_short D k
  have hb := (bridges_free D F).strict hm hn
  rw [Finset.card_sdiff_of_subset (cyclic_sub _ _)] at hb
  exact ⟨cyclicEdges D F,fun S hs => hf S (hs.trans (cyclic_sub _ _)),
    fun _ h => cyclic_witness h,by omega⟩

end
end PaperMath.Graph
