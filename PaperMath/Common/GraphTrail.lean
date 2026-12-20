module

public import PaperMath.Common.GraphEdges

/-! L.2 and L.5. Trails in labelled multigraphs. A zero column allows a loop. Any chosen orientation of an edge of a circuit extends to a closed trail covering the entire circuit. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def Link (D : Mat n r) (e : Fin r) (u v : Fin n) := D.col e = point u + point v
def Multi (D : Mat n r) := ∀ e, ∃ u v, Link D e u v

theorem Incidence.multi (hD : Incidence D) : Multi D := by
  intro e
  obtain ⟨u,v,h⟩ := hD e
  exact ⟨u,v,h.2⟩

theorem Multi.other (hD : Multi D) (e : Fin r) {u : Fin n} (h : D u e ≠ 0) :
    ∃ v, Joins D e u v := by
  obtain ⟨v,w,hw⟩ := hD e
  by_cases hv : v = w
  · subst w
    change D.col e u ≠ 0 at h
    rw [show D.col e = _ from hw,add_self] at h
    exact (h rfl).elim
  have hj : Joins D e v w := ⟨hv,hw⟩
  rcases (hj.mem u).mp h with rfl|rfl
  · exact ⟨_,hj⟩
  · exact ⟨_,hj.swap⟩

inductive Trail (D : Mat n r) : Fin n → Fin n → Edges r → Prop where
  | nil (u) : Trail D u u ∅
  | step {e u v w F} : Link D e u v → e ∉ F → Trail D v w F → Trail D u w (insert e F)

theorem Trail.boundary {u v : Fin n} {F : Edges r} (ht : Trail D u v F) :
    D.mulVec (ind F) = point u + point v := by
  induction ht with
  | nil u => simp [mul_ind,add_self]
  | @step e u w v F he hn _ ih =>
    rw [mul_ind,Finset.sum_insert hn,← mul_ind,ih,show D.col e = _ from he,
      ← add_assoc,add_assoc (point u),add_self,add_zero]

theorem erase_boundary {F : Edges r} {e : Fin r} (he : e ∈ F) :
    D.mulVec (ind (F.erase e)) = D.col e + D.mulVec (ind F) := by
  rw [mul_ind,mul_ind,← Finset.add_sum_erase F _ he,← add_assoc,add_self,zero_add]

theorem find_trail (hD : Multi D) {u v : Fin n} {F : Edges r}
    (h : D.mulVec (ind F) = point u + point v) :
    ∃ S ⊆ F, Trail D u v S := by
  induction F using Finset.strongInductionOn generalizing u with
  | _ F ih =>
    by_cases huv : u = v
    · subst v
      exact ⟨∅,Finset.empty_subset _,.nil _⟩
    have hu : u ∈ supp (D.mulVec (ind F)) := by
      simp [h,point_ne (Ne.symm huv)]
    have hm := boundary_subset D _ hu
    rw [supp_ind] at hm
    obtain ⟨e,he,heu⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨w,hw⟩ := hD.other e (u := u) ((mem_supp (x := D.col e)).mp heu)
    have hb : D.mulVec (ind (F.erase e)) = point w + point v := by
      rw [erase_boundary he,h,hw.2,add_comm (point u) (point w),
        ← add_assoc,add_assoc (point w),add_self,add_zero]
    obtain ⟨S,hs,ht⟩ := ih _ (Finset.erase_ssubset he) hb
    exact ⟨insert e S,Finset.insert_subset he (hs.trans (Finset.erase_subset _ _)),
      .step hw.2 (fun ha => Finset.notMem_erase _ _ (hs ha)) ht⟩

theorem Circuit.trail (hD : Multi D) {F : Edges r} (hc : Circuit D F)
    {e : Fin r} (he : e ∈ F) {u v : Fin n} (hl : Link D e u v) :
    Trail D v u (F.erase e) := by
  have hb : D.mulVec (ind (F.erase e)) = point v + point u := by
    rw [erase_boundary he,hc.2.1,add_zero,show D.col e = _ from hl,add_comm]
  obtain ⟨S,hs,ht⟩ := find_trail hD hb
  have hn : e ∉ S := fun h => Finset.notMem_erase _ _ (hs h)
  have ht' : Trail D u u (insert e S) := .step hl hn ht
  have hsf := hc.2.2 (insert e S) (Finset.insert_subset he (hs.trans
    (Finset.erase_subset _ _))) (Finset.insert_nonempty _ _) (ht'.boundary.trans (add_self _))
  rwa [← hsf,Finset.erase_insert hn]

theorem circuit_through {F : Edges r} (hf : EvenSet D F) {e : Fin r} (he : e ∈ F) :
    ∃ S ⊆ F, Circuit D S ∧ e ∈ S := by
  let U := F.powerset.filter fun S => e ∈ S ∧ EvenSet D S
  have hU : F ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,he,hf⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_min_image U Finset.card ⟨F,hU⟩
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp h1
  have hmin (T) (ht : T ⊆ S) (het : e ∈ T) (heven : EvenSet D T) : T = S :=
    Finset.eq_of_subset_of_card_le ht (hm T (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (ht.trans hs),het,heven⟩))
  refine ⟨S,hs,⟨⟨e,h2⟩,h3,?_⟩,h2⟩
  intro T ht hn hev
  by_cases h : e ∈ T
  · exact hmin T ht h hev
  have ht' := hmin (S \ T) Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨h2,h⟩) (h3.diff hev ht)
  obtain ⟨f,hf⟩ := hn
  have hm' : f ∈ S \ T := ht'.symm ▸ ht hf
  exact ((Finset.mem_sdiff.mp hm').2 hf).elim

end
end PaperMath.Graph
