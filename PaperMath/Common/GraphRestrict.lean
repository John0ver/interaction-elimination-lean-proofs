module

public import PaperMath.Common.GraphPrune

/-! L.2. Restriction to surviving edges, renumbered by a bijection. The deleted edges are absent from both the incidence matrix and its kernel. No isolated coordinate is retained. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def labels (F : Edges r) : Fin F.card ≃ F :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm

def label (F : Edges r) (i : Fin F.card) : Fin r := (labels F i).val

theorem label_mem (F : Edges r) (i : Fin F.card) : label F i ∈ F := (labels F i).property

theorem label_inj (F : Edges r) : Function.Injective (label F) :=
  fun _ _ h => (labels F).injective (Subtype.ext h)

theorem label_surj {F : Edges r} {e : Fin r} (he : e ∈ F) : ∃ i, label F i = e :=
  ⟨(labels F).symm ⟨e,he⟩,by simp [label]⟩

def restrictEdges (D : Mat n r) (F : Edges r) : Mat n F.card := D.submatrix id (label F)

theorem restrict_col (D : Mat n r) (F : Edges r) (i : Fin F.card) :
    (restrictEdges D F).col i = D.col (label F i) := rfl

theorem restrict_even (D : Mat n r) (F : Edges r) (T : Edges F.card) :
    EvenSet (restrictEdges D F) T ↔ EvenSet D (T.image (label F)) := by
  simp only [EvenSet,mul_ind,Finset.sum_image (label_inj F).injOn,restrict_col]

theorem Multi.restrictEdges (hm : Multi D) (F : Edges r) : Multi (restrictEdges D F) :=
  fun i => hm (label F i)

theorem Bounded.restrictEdges (hb : Bounded D) (F : Edges r) : Bounded (restrictEdges D F) := by
  intro u
  apply le_trans _ (hb u)
  apply Finset.card_le_card_of_injOn (label F)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · exact (label_inj F).injOn

theorem LongEdges.restrict {F : Edges r} {k : ℕ} (hl : LongEdges D k F) :
    LongEdges (restrictEdges D F) k Finset.univ := by
  intro T _ hn he
  have ht : T.image (label F) ⊆ F :=
    Finset.image_subset_iff.mpr fun i _ => label_mem F i
  have h := hl _ ht (hn.image _) ((restrict_even _ _ _).mp he)
  rwa [Finset.card_image_of_injective _ (label_inj F)] at h

theorem restrict_noBridge {F : Edges r}
    (ha : ∀ e ∈ F, ∃ S ⊆ F, Circuit D S ∧ e ∈ S) : NoBridge (restrictEdges D F) := by
  intro i
  obtain ⟨S,hs,hc,hi⟩ := ha _ (label_mem F i)
  let T := Finset.univ.filter fun l => label F l ∈ S
  have ht : T.image (label F) = S := by
    ext e
    constructor
    · rintro he
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hl).2
    · intro he
      obtain ⟨l,rfl⟩ := label_surj (hs he)
      exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  have h : EvenSet (restrictEdges D F) T := by
    rw [restrict_even,ht]
    exact hc.2.1
  refine ⟨ind T,h,?_⟩
  rw [← mem_supp,supp_ind]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩

theorem LongEdges.simple {k : ℕ} (hl : LongEdges D k Finset.univ) (hm : Multi D)
    (hk : 2 ≤ k) : Simple D := by
  constructor
  · intro e
    obtain ⟨u,v,he⟩ := hm e
    refine ⟨u,v,?_,he⟩
    intro h
    subst v
    have hv : EvenSet D {e} := by
      rw [EvenSet,mul_ind,Finset.sum_singleton,show D.col e = _ from he,add_self]
    have := hl {e} (Finset.subset_univ _) (Finset.singleton_nonempty _) hv
    simp at this
    omega
  · intro e f he
    by_contra hn
    have hv : EvenSet D {e,f} := by
      simp [EvenSet,mul_ind,hn,he,add_self]
    have h := hl {e,f} (Finset.subset_univ _) (Finset.insert_nonempty _ _) hv
    rw [Finset.card_pair hn] at h
    omega

theorem LongEdges.girth {k : ℕ} (hl : LongEdges D k Finset.univ) (hb : NoBridge D)
    (hr : 0 < r) : ∃ g, Girth D g ∧ k < g := by
  obtain ⟨x,hx,h0⟩ := hb ⟨0,hr⟩
  obtain ⟨S,_,hc⟩ := even_subset (D := D) (F := supp x)
    ⟨⟨0,hr⟩,mem_supp.mpr h0⟩ (by simp [EvenSet,hx])
  let C := Finset.univ.filter (Circuit D)
  have hs : S ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  obtain ⟨T,ht,hmin⟩ := Finset.exists_min_image C Finset.card ⟨S,hs⟩
  have hct := (Finset.mem_filter.mp ht).2
  exact ⟨T.card,⟨fun U hu => hmin U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩),
    T,hct,rfl⟩,hl T (Finset.subset_univ _) hct.1 hct.2.1⟩

end
end PaperMath.Graph
