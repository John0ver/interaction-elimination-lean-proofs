module

public import PaperMath.Appendix.L2

/-! L.29. Bound the circuits of the supplied graph, without assuming it came from the random construction. From a given vertex there are at most eight choices at every step. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def destination (D : Mat n r) (u : Fin n) (e : Fin r) :=
  if h : ∃ v, Link D e u v then h.choose else u

theorem Link.next {e : Fin r} {u v : Fin n} (he : Link D e u v) :
    destination D u e = v := by
  have h : ∃ w, Link D e u w := ⟨v,he⟩
  unfold destination
  split
  case isFalse hn => exact (hn h).elim
  exact point_inj (add_left_cancel (h.choose_spec.symm.trans he))

theorem Link.joins (hD : Incidence D) {e : Fin r} {u v : Fin n} (he : Link D e u v) :
    Joins D e u v := by
  refine ⟨?_,he⟩
  intro h
  subst v
  have hz := hD.two e
  rw [show D.col e = _ from he,add_self] at hz
  simp [supp,binarySupport] at hz

def walksFrom (D : Mat n r) (u : Fin n) : ℕ → Finset (Edges r)
  | 0 => {∅}
  | k+1 => (inc D Finset.univ u).biUnion fun e =>
      (walksFrom D (destination D u e) k).image (insert e)

theorem walk_set_card (hb : Bounded D) (u : Fin n) (k : ℕ) :
    (walksFrom D u k).card ≤ 8^k := by
  induction k generalizing u with
  | zero => simp [walksFrom]
  | succ k ih =>
    rw [walksFrom,pow_succ']
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _e ∈ inc D Finset.univ u, 8^k :=
        Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (ih _)
      _ ≤ _ := by
        rw [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hb u)

theorem Trail.mem_walks (hD : Incidence D) {u v : Fin n} {F : Edges r}
    (ht : Trail D u v F) : F ∈ walksFrom D u F.card := by
  induction ht with
  | nil u => simp [walksFrom]
  | @step e u v w F he hn _ ih =>
    rw [Finset.card_insert_of_notMem hn,walksFrom]
    have hm : e ∈ inc D Finset.univ u := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((he.joins hD).mem u).mpr (Or.inl rfl)⟩
    exact Finset.mem_biUnion.mpr ⟨e,hm,Finset.mem_image.mpr ⟨F,by rw [he.next]; exact ih,rfl⟩⟩

theorem cycle_card (hD : Incidence D) (hb : Bounded D) (k : ℕ) :
    (cycles D k).card ≤ n*8^k := by
  have hc : cycles D k ⊆ Finset.univ.biUnion (fun u => walksFrom D u k) := by
    intro F hF
    obtain ⟨hv,rfl⟩ := mem_cycles.mp hF
    obtain ⟨e,he⟩ := hv.1
    obtain ⟨u,v,hl⟩ := hD e
    have ht : Trail D u u F := by
      have h' : Trail D u u (insert e (F.erase e)) :=
        .step hl.2 (Finset.notMem_erase _ _) (hv.trail hD.multi he hl.2)
      rwa [Finset.insert_erase he] at h'
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,ht.mem_walks hD⟩
  apply (Finset.card_le_card hc).trans
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (fun u _ => walk_set_card hb u k)).trans_eq (by simp)

end
end PaperMath.Graph
