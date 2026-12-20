module

public import PaperMath.Common.GraphSample

/-! L.2. Orient a circuit with a prescribed first slot, including the one-edge and two-edge cases. Equality of the label set and the number of indices implies that each edge is used exactly once. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def prepend (d : Slot n) (f : ℕ → Slot n) : ℕ → Slot n
  | 0 => d
  | k+1 => f k

def InOrder (ω : Sample n) (F : Edges (4*n)) (f : ℕ → Slot n) :=
  (∀ k < F.card, (ω (flipSlot (f k))).1 = (ω (f (k+1))).1) ∧
  (∀ e, e ∈ F ↔ ∃ k < F.card, (f k).1 = e)

theorem InOrder.prepend_edge {ω : Sample n} {F : Edges (4*n)} {f : ℕ → Slot n}
    (h : InOrder ω F f) {d : Slot n} (hd : d.1 ∉ F) (ha : (ω (flipSlot d)).1 = (ω (f 0)).1) :
    InOrder ω (insert d.1 F) (prepend d f) := by
  unfold InOrder
  rw [Finset.card_insert_of_notMem hd]
  constructor
  · intro k hk
    cases k with
    | zero => exact ha
    | succ k => exact h.1 k (Nat.lt_of_succ_lt_succ hk)
  · intro e
    rw [Finset.mem_insert,h.2]
    constructor
    · rintro (rfl|⟨k,hk,he⟩)
      · exact ⟨0,Nat.succ_pos _,rfl⟩
      · exact ⟨k+1,Nat.succ_lt_succ hk,he⟩
    · rintro ⟨k,hk,he⟩
      cases k with
      | zero => exact Or.inl he.symm
      | succ k => exact Or.inr ⟨k,Nat.lt_of_succ_lt_succ hk,he⟩

theorem Trail.array {ω : Sample n} {u v : Fin n} {F : Edges (4*n)}
    (ht : Trail (sampleMat ω) u v F)
    (hn : ∀ e ∈ F, (sampleMat ω).col e ≠ 0)
    (z : Slot n) (hz : (ω z).1 = v) :
    ∃ f, InOrder ω F f ∧ f F.card = z ∧ (ω (f 0)).1 = u := by
  induction ht with
  | nil u => exact ⟨fun _ => z,by simp [InOrder],rfl,hz⟩
  | @step e u w v F he hne ht ih =>
    obtain ⟨d,hd,h1,h2⟩ := sample_orient he (hn e (Finset.mem_insert_self _ _))
    subst e
    obtain ⟨f,hf,hz',hw⟩ := ih (fun a ha => hn a (Finset.mem_insert_of_mem ha)) hz
    refine ⟨prepend d f,hf.prepend_edge hne (h2.trans hw.symm),?_,h1⟩
    rw [Finset.card_insert_of_notMem hne]
    exact hz'

theorem wrap {α : Type} {j : ℕ} (f : ℕ → α) (h : f j = f 0) (i : Fin j) :
    f ((finRotate j i).val) = f (i.val + 1) := by
  cases j with
  | zero => exact Fin.elim0 i
  | succ j =>
    by_cases hi : i = Fin.last j
    · subst i
      rw [finRotate_last,Fin.val_zero,Fin.val_last,h]
    · have hl : i < Fin.last j := lt_of_le_of_ne (Fin.le_last i) hi
      rw [finRotate_apply,Fin.val_add_one_of_lt hl]

def orbitEdges {j : ℕ} (f : Fin j → Slot n) :=
  Finset.univ.image (fun i => (f i).1)

theorem Circuit.sequence {ω : Sample n} {F : Edges (4*n)}
    (hc : Circuit (sampleMat ω) F) {d : Slot n} (hd : d.1 ∈ F)
    {j : ℕ} [NeZero j] (hj : F.card = j) :
    ∃ f : Fin j → Slot n, f 0 = d ∧ orbitEdges f = F ∧
      Function.Injective (fun i => (f i).1) ∧
      ∀ i, (ω (flipSlot (f i))).1 = (ω (f (finRotate j i))).1 := by
  have ht := hc.trail (sample_multi ω) hd (sample_link ω d)
  obtain ⟨g,hg,hend,hstart⟩ := ht.array (hc.rest_ne hd) d rfl
  let f := prepend d g
  have hf : InOrder ω F f := by
    have h := hg.prepend_edge (Finset.notMem_erase d.1 F) hstart.symm
    rwa [Finset.insert_erase hd] at h
  have hf' : f j = f 0 := by
    have h : (F.erase d.1).card + 1 = j := by
      rw [Finset.card_erase_add_one hd,hj]
    rw [← h]
    exact hend
  let p : Fin j → Slot n := fun i => f i.val
  have hset : orbitEdges p = F := by
    ext e
    rw [orbitEdges,Finset.mem_image,hf.2,hj]
    constructor
    · rintro ⟨i,_,hi⟩
      exact ⟨i,i.isLt,hi⟩
    · rintro ⟨k,hk,he⟩
      exact ⟨⟨k,hk⟩,Finset.mem_univ _,he⟩
  refine ⟨p,rfl,hset,?_,?_⟩
  · rw [← Set.injOn_univ,← Finset.coe_univ,← Finset.card_image_iff]
    change (orbitEdges p).card = _
    rw [hset,hj,Finset.card_univ,Fintype.card_fin]
  · intro i
    change (ω (flipSlot (f i.val))).1 = (ω (f (finRotate j i).val)).1
    rw [wrap f hf']
    exact hf.1 i.val (hj.symm ▸ i.isLt)

end
end PaperMath.Graph
