module

public import PaperMath.Appendix.L2

/-! L.5–L.8. Loops and non-loop parallel pairs are precisely the first two circuit sizes. Count every circuit flag among the closed labelled walks. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem circuit_one (e : Fin r) : Circuit D {e} ↔ D.col e = 0 := by
  constructor
  · intro h
    simpa only [EvenSet,mul_ind,Finset.sum_singleton] using h.2.1
  · intro h
    refine ⟨Finset.singleton_nonempty _,by rw [EvenSet,mul_ind,Finset.sum_singleton,h],?_⟩
    intro S hs hS _
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_singleton]
    exact Finset.card_pos.mpr hS

theorem loop_iff (ω : Sample n) (e : Fin (4*n)) :
    {e} ∈ cycles (sampleMat ω) 1 ↔ (ω (e,false)).1 = (ω (e,true)).1 := by
  simp only [mem_cycles,circuit_one,Finset.card_singleton,and_true]
  change point (ω (e,false)).1 + point (ω (e,true)).1 = 0 ↔ _
  rw [add_eq_zero,point_inj.eq_iff]

theorem circuit_two {e f : Fin r} (hne : e ≠ f) :
    Circuit D {e,f} ↔ D.col e = D.col f ∧ D.col e ≠ 0 := by
  have he : EvenSet D {e,f} ↔ D.col e = D.col f := by
    rw [EvenSet,mul_ind,Finset.sum_insert (by simp [hne]),Finset.sum_singleton,add_eq_zero]
  constructor
  · intro h
    refine ⟨he.mp h.2.1,?_⟩
    intro hz
    have hh := h.2.2 {e} (by simp) (Finset.singleton_nonempty _) ((circuit_one e).mpr hz).2.1
    have hh' := congrArg Finset.card hh
    rw [Finset.card_singleton,Finset.card_pair hne] at hh'
    omega
  · rintro ⟨hc,hz⟩
    refine ⟨Finset.insert_nonempty _ _,he.mpr hc,?_⟩
    intro S hs hS h0
    by_cases h : S.card = 1
    · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp h
      have hu := Finset.singleton_subset_iff.mp hs
      have hzero : D.col u = 0 := by simpa [EvenSet,mul_ind] using h0
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact (hz hzero).elim
      · exact (hz (hc.trans hzero)).elim
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_pair hne]
    have := Finset.card_pos.mpr hS
    omega

theorem parallel_iff (ω : Sample n) {e f : Fin (4*n)} (hne : e ≠ f) :
    {e,f} ∈ cycles (sampleMat ω) 2 ↔
      (sampleMat ω).col e = (sampleMat ω).col f ∧ (ω (e,false)).1 ≠ (ω (e,true)).1 := by
  simp only [mem_cycles,circuit_two hne,Finset.card_pair hne,and_true]
  have h := loop_iff ω e
  simp only [mem_cycles,circuit_one,Finset.card_singleton,and_true] at h
  exact and_congr_right fun _ => not_congr h

theorem flags_walk (ω : Sample n) (j : ℕ) [NeZero j] :
    2*j*(cycles (sampleMat ω) j).card ≤ (walks ω j).card := by
  let readFlag : (Fin j → Slot n) → Edges (4*n) × Slot n := fun f => (orbitEdges f,f 0)
  have h : flags (sampleMat ω) j ⊆ (walks ω j).image readFlag := by
    rintro ⟨F,d⟩ hFd
    obtain ⟨⟨hc,hj⟩,hd⟩ := mem_flags.mp hFd
    obtain ⟨f,h0,hf,_,hl⟩ := hc.sequence hd hj
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,
      by simp [readFlag,h0,hf]⟩
  rw [← flags_card]
  exact (Finset.card_le_card h).trans Finset.card_image_le

end
end PaperMath.Graph
