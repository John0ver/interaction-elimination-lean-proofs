module

public import PaperMath.Common.GraphRank

/-! L.1 with the non-isolated vertices n₊ and the components they meet c₊. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

local instance eqComponent (D : Mat n r) : DecidableEq (Components D) := Classical.decEq _

def activeVertices (D : Mat n r) : Edges n :=
  Finset.univ.filter fun u => ∃ e, D u e ≠ 0

def activeComponents (D : Mat n r) := (activeVertices D).image (component D)

theorem isolated_component {u v : Fin n} (hu : u ∉ activeVertices D)
    (h : component D u = component D v) : v = u := by
  have hz : ∀ e, ¬ D u e ≠ 0 :=
    fun e he => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he⟩)
  have he : ∀ a b, Adj D a b → (a = u) = (b = u) := by
    rintro a b ⟨e,hj⟩
    apply propext
    constructor
    · rintro rfl
      exact (hz e ((hj.mem _).mpr (Or.inl rfl))).elim
    · rintro rfl
      exact (hz e ((hj.mem _).mpr (Or.inr rfl))).elim
  let p : Components D → Prop := Quot.lift (fun a => a = u) he
  exact (show p (component D v) from (congrArg p h).mp (show p (component D u) from rfl))

theorem rank_active (hD : Incidence D) :
    D.rank + (activeComponents D).card = (activeVertices D).card ∧
    2 * (activeComponents D).card ≤ (activeVertices D).card := by
  let V := activeVertices D
  let B := activeComponents D
  let f := component D
  have hi : Set.InjOn f (↑(Vᶜ) : Set (Fin n)) := fun _ hx _ _ he =>
    (isolated_component (Finset.mem_compl.mp hx) he).symm
  have hd : Disjoint B (Vᶜ.image f) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp hc
    have h := isolated_component (Finset.mem_compl.mp hu) hv'.symm
    exact Finset.mem_compl.mp hu (h ▸ hv)
  have hall : B ∪ Vᶜ.image f = Finset.univ := by
    ext c
    obtain ⟨u,rfl⟩ := component_onto D c
    by_cases hu : u ∈ V
    · exact iff_of_true (Finset.mem_union_left _ (Finset.mem_image_of_mem f hu)) (Finset.mem_univ _)
    · exact iff_of_true (Finset.mem_union_right _ (Finset.mem_image_of_mem f
        (Finset.mem_compl.mpr hu))) (Finset.mem_univ _)
  have hs := congrArg Finset.card hall
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_iff.mpr hi,Finset.card_univ] at hs
  have ha := Finset.card_add_card_compl V
  rw [Fintype.card_fin] at ha
  have hm := rank_components hD
  have two (c) (hc : c ∈ B) : 2 ≤ (V.filter fun v => f v = c).card := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨e,he⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨v,hj⟩ := hD.other e he
    have hv : v ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e,(hj.mem v).mpr (Or.inr rfl)⟩
    have hv' : f v = f u := (Quot.sound (show Adj D u v from ⟨e,hj⟩)).symm
    exact Finset.one_lt_card.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩,
      v,Finset.mem_filter.mpr ⟨hv,hv'⟩,hj.1⟩
  have hcount := Finset.sum_le_sum two
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_card_fiberwise_eq_card_filter V B f] at hcount
  have hle := Finset.card_le_card (Finset.filter_subset (fun x => f x ∈ B) V)
  change D.rank + B.card = V.card ∧ 2*B.card ≤ V.card
  omega

theorem active_bounds (hD : Incidence D) (hb : Bounded D) :
    let a := (activeVertices D).card
    let c := (activeComponents D).card
    r ≤ 4*a ∧ 2*c ≤ a ∧ D.rank = a-c ∧ a ≤ 2*D.rank ∧ r ≤ 8*D.rank := by
  intro a c
  have he : (∑ u ∈ activeVertices D, (inc D Finset.univ u).card) = 2*r := by
    have hall := degree_sum hD Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hall
    rw [← hall]
    apply Finset.sum_subset (Finset.subset_univ _) 
    intro u _ hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,(Finset.mem_filter.mp he).2⟩)
  have h := Finset.sum_le_sum (s := activeVertices D) (fun u _ => hb u)
  rw [he,Finset.sum_const,smul_eq_mul] at h
  obtain ⟨ha,hb'⟩ := rank_active hD
  dsimp [a,c]
  omega

end
end PaperMath.Graph
