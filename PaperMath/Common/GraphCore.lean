module

public import PaperMath.Common.GraphEdges

/-! The temporary minimum-degree-three subgraph in L.1 is selected by minimal cardinality among vertex sets still carrying more than twice as many edges. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

def inside (D : Mat n r) (F : Edges r) (U : Finset (Fin n)) :=
  F.filter fun e => supp (D.col e) ⊆ U

def touches (D : Mat n r) (F : Edges r) (U : Finset (Fin n)) :=
  F.filter fun e => ∃ u ∈ U, D u e ≠ 0

theorem inc_sum (D : Mat n r) (F : Edges r) (U : Finset (Fin n)) :
    (∑ u ∈ U, (inc D F u).card) = ∑ e ∈ F, (U.filter fun u => D u e ≠ 0).card := by
  simp only [inc,Finset.card_filter]
  rw [Finset.sum_comm]

theorem two_counts (hD : Incidence D) (F : Edges r) (U : Finset (Fin n)) :
    (∑ u ∈ U, (inc D F u).card) = (touches D F U).card + (inside D F U).card := by
  rw [inc_sum,touches,inside,Finset.card_filter (fun e => ∃ u ∈ U, D u e ≠ 0),
    Finset.card_filter (fun e => supp (D.col e) ⊆ U),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨u,v,h⟩ := hD e
  have ha : (U.filter fun i => D i e ≠ 0) = (supp (D.col e)).filter fun i => i ∈ U := by
    ext i
    simp [and_comm]
  have hb : (∃ i ∈ U, D i e ≠ 0) ↔ u ∈ U ∨ v ∈ U := by
    simp only [h.mem]
    grind
  rw [ha,h.ends,if_congr hb rfl rfl]
  have hn := h.1
  have hh : ({u,v} : Finset (Fin n)) ⊆ U ↔ u ∈ U ∧ v ∈ U := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  rw [Finset.card_filter,Finset.sum_insert (by simp [hn]),Finset.sum_singleton]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu,hv,hh]

theorem degree_sum (hD : Incidence D) (F : Edges r) :
    (∑ u, (inc D F u).card) = 2*F.card := by
  rw [inc_sum]
  have h (e : Fin r) : (Finset.univ.filter fun u => D u e ≠ 0).card = 2 := hD.two e
  simp [h,Nat.mul_comm]

theorem Bounded.edges (hb : Bounded D) (hD : Incidence D) : r ≤ 4*n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hb u)
  rw [degree_sum hD] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

theorem core (hD : Incidence D) {F : Edges r} (hd : 2*n < F.card) :
    ∃ (V : Finset (Fin n)) (E : Edges r), V.Nonempty ∧ E ⊆ F ∧
      (∀ e ∈ E, supp (D.col e) ⊆ V) ∧ ∀ u ∈ V, 3 ≤ (inc D E u).card := by
  let S := Finset.univ.filter (fun V : Finset (Fin n) => 2*V.card < (inside D F V).card)
  have h0 : (Finset.univ : Finset (Fin n)) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [inside,Finset.filter_true_of_mem (fun _ _ => Finset.subset_univ _)]
    simpa using hd
  obtain ⟨V,hv,hmin⟩ := Finset.exists_min_image S Finset.card ⟨_,h0⟩
  let E := inside D F V
  have he : 2*V.card < E.card := (Finset.mem_filter.mp hv).2
  have hx (e) (h : e ∈ E) : supp (D.col e) ⊆ V := (Finset.mem_filter.mp h).2
  obtain ⟨e,hee⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have hnv := (Finset.card_pos.mp (by rw [hD.two e]; decide : 0 < (supp (D.col e)).card)).mono
    (hx e hee)
  refine ⟨V,E,hnv,Finset.filter_subset _ _,hx,?_⟩
  intro u hu
  have hsub : E \ (inc D E u) ⊆ inside D F (V.erase u) := by
    intro f hf
    obtain ⟨hfe,hfn⟩ := Finset.mem_sdiff.mp hf
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfe).1,?_⟩
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,hx f hfe hi⟩
    rintro rfl
    exact hfn (Finset.mem_filter.mpr ⟨hfe,(mem_supp (x := D.col f)).mp hi⟩)
  have hle : (inside D F (V.erase u)).card ≤ 2*(V.erase u).card := by
    by_contra! h
    exact (not_le.mpr (Finset.card_erase_lt_of_mem hu))
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have h := (Finset.card_le_card hsub).trans hle
  rw [Finset.card_sdiff_of_subset (show inc D E u ⊆ E from Finset.filter_subset _ _),
    Finset.card_erase_of_mem hu] at h
  have hvp := Finset.card_pos.mpr hnv
  omega

end
end PaperMath.Graph
