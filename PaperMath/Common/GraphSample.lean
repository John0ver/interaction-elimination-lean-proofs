module

public import PaperMath.Common.GraphTrail
public import PaperMath.Common.GraphStubs

/-! L.2. The incidence matrix from a random matching, including loops and parallel edges. Only non-loop edges enter the binary degree. The underlying stub degree is eight. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def sampleMat (ω : Sample n) : Mat n (4*n) :=
  Matrix.of fun u e => (point (ω (e,false)).1 + point (ω (e,true)).1) u

theorem sample_link (ω : Sample n) (d : Slot n) :
    Link (sampleMat ω) d.1 (ω d).1 (ω (flipSlot d)).1 := by
  obtain ⟨e,b⟩ := d
  cases b
  · rfl
  · exact add_comm (point (ω (e,false)).1) (point (ω (e,true)).1)

theorem sample_multi (ω : Sample n) : Multi (sampleMat ω) :=
  fun e => ⟨_,_,sample_link ω (e,false)⟩

theorem sample_incident (ω : Sample n) {e : Fin (4*n)} {u : Fin n}
    (h : sampleMat ω u e ≠ 0) : ∃ b : Bool, (ω (e,b)).1 = u := by
  by_contra h'
  push Not at h'
  apply h
  change (point (ω (e,false)).1 + point (ω (e,true)).1) u = 0
  simp [point_ne (h' false),point_ne (h' true)]

theorem sample_bounded (ω : Sample n) : Bounded (sampleMat ω) := by
  intro u
  have hs : inc (sampleMat ω) Finset.univ u ⊆
      Finset.univ.image (fun b : Fin 8 => (ω.symm (u,b)).1) := by
    intro e he
    obtain ⟨b,hb⟩ := sample_incident ω (Finset.mem_filter.mp he).2
    apply Finset.mem_image.mpr
    refine ⟨(ω (e,b)).2,Finset.mem_univ _,?_⟩
    rw [← hb,Prod.mk.eta,Equiv.symm_apply_apply]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

theorem point_inj : Function.Injective (point (n := n)) := by
  intro u v he
  simpa using congrArg supp he

theorem sample_orient {ω : Sample n} {e : Fin (4*n)} {u v : Fin n}
    (h : Link (sampleMat ω) e u v) (hz : (sampleMat ω).col e ≠ 0) :
    ∃ d : Slot n, d.1 = e ∧ (ω d).1 = u ∧ (ω (flipSlot d)).1 = v := by
  have huv : u ≠ v := fun he => hz (h.trans (add_eq_zero.mpr (congrArg point he)))
  have hj : Joins (sampleMat ω) e u v := ⟨huv,h⟩
  obtain ⟨b,hb⟩ := sample_incident ω ((hj.mem u).mpr (Or.inl rfl))
  refine ⟨(e,b),rfl,hb,?_⟩
  apply point_inj
  apply add_left_cancel (a := point u)
  have hl := sample_link ω (e,b)
  unfold Link at hl h
  rw [hb] at hl
  exact hl.symm.trans h

theorem Circuit.rest_ne {F : Edges r} (hc : Circuit D F) {e : Fin r} (he : e ∈ F)
    (f : Fin r) (hf : f ∈ F.erase e) : D.col f ≠ 0 := by
  intro h
  have h1 := Finset.mem_erase.mp hf
  have h2 := hc.2.2 {f} (Finset.singleton_subset_iff.mpr h1.2)
    (Finset.singleton_nonempty _) (by simpa [EvenSet,mul_ind] using h)
  have : e ∈ ({f} : Edges r) := h2.symm ▸ he
  exact h1.1 (Finset.mem_singleton.mp this).symm

end
end PaperMath.Graph
