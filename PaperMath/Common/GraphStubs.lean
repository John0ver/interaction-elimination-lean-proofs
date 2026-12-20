module

public import PaperMath.Common.GraphEdges

/-! L.2. The uniform sample space of ordered, oriented matchings of labelled stubs. Each matching is induced by a uniformly labelled array of two-ended edge slots. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


abbrev Stub (n : ℕ) := Fin n × Fin 8
abbrev Slot (n : ℕ) := Fin (4*n) × Bool
abbrev Sample (n : ℕ) := Slot n ≃ Stub n
def flipSlot (d : Slot n) : Slot n := (d.1,!d.2)
def mate (ω : Sample n) (a : Stub n) : Stub n := ω (flipSlot (ω.symm a))

@[simp] theorem stub_card (n : ℕ) : Fintype.card (Stub n) = 8*n := by
  simp [Stub,Nat.mul_comm]

theorem sample_exists (n : ℕ) : Nonempty (Sample n) := by
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  rw [stub_card]
  simp [Slot]
  ring

theorem sample_pos (n : ℕ) : 0 < Fintype.card (Sample n) :=
  Fintype.card_pos_iff.mpr (sample_exists n)

@[simp] theorem flip_flip (d : Slot n) : flipSlot (flipSlot d) = d := by simp [flipSlot]
@[simp] theorem flip_fst (d : Slot n) : (flipSlot d).1 = d.1 := rfl
theorem flip_ne (d : Slot n) : flipSlot d ≠ d := by
  rintro h
  have : (!d.2) = d.2 := congrArg Prod.snd h
  cases d.2 <;> simp_all

@[simp] theorem mate_slot (ω : Sample n) (d : Slot n) : mate ω (ω d) = ω (flipSlot d) := by
  simp [mate]

@[simp] theorem mate_mate (ω : Sample n) (a : Stub n) : mate ω (mate ω a) = a := by
  simp [mate]

theorem mate_ne (ω : Sample n) (a : Stub n) : mate ω a ≠ a := by
  unfold mate
  intro h
  exact flip_ne (ω.symm a) (ω.injective (h.trans (ω.apply_symm_apply a).symm))

theorem mate_trans (ω : Sample n) (σ : Equiv.Perm (Stub n)) (a : Stub n) :
    mate (ω.trans σ) (σ a) = σ (mate ω a) := by simp [mate]

variable {ι : Type} {A : ι × Bool → Stub n} {I : Finset ι}

def used (A : ι × Bool → Stub n) (I : Finset ι) :=
  (I ×ˢ (Finset.univ : Finset Bool)).image A
def pool (A : ι × Bool → Stub n) (I : Finset ι) (a : Stub n) :=
  (Finset.univ : Finset (Stub n)) \ insert a (used A I)
def matchesOn (A : ι × Bool → Stub n) (I : Finset ι) :=
  Finset.univ.filter fun ω : Sample n => ∀ i ∈ I, mate ω (A (i,false)) = A (i,true)

theorem used_mem {i : ι} (hi : i ∈ I) (b : Bool) : A (i,b) ∈ used A I :=
  Finset.mem_image.mpr ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩

theorem used_fresh (ha : Function.Injective A) {i : ι} (hi : i ∉ I) (b : Bool) :
    A (i,b) ∉ used A I := by
  intro h
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  have := ha he
  subst p
  exact hi (Finset.mem_product.mp hp).1

theorem used_card (ha : Function.Injective A) (I : Finset ι) : (used A I).card = 2*I.card := by
  rw [used,Finset.card_image_of_injective _ ha,Finset.card_product]
  simp [Nat.mul_comm]

@[simp] theorem mem_pool {a b : Stub n} : b ∈ pool A I a ↔ b ≠ a ∧ b ∉ used A I := by
  simp [pool]

theorem pool_card (ha : Function.Injective A) {a : Stub n} (hu : a ∉ used A I) :
    (pool A I a).card = 8*n-2*I.card-1 := by
  rw [pool,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_insert_of_notMem hu,
    Finset.card_univ,stub_card,used_card ha]
  omega

@[simp] theorem mem_matches {ω : Sample n} : ω ∈ matchesOn A I ↔
    ∀ i ∈ I, mate ω (A (i,false)) = A (i,true) := by simp [matchesOn]

theorem mate_used {ω : Sample n} (h : ω ∈ matchesOn A I) {b : Stub n} (hb : b ∈ used A I) :
    mate ω b ∈ used A I := by
  obtain ⟨⟨i,v⟩,hp,rfl⟩ := Finset.mem_image.mp hb
  have hi : i ∈ I := (Finset.mem_product.mp hp).1
  have h' := mem_matches.mp h i hi
  cases v
  · rw [h']
    exact used_mem hi _
  · rw [← h',mate_mate]
    exact used_mem hi _

theorem mate_free {ω : Sample n} (h : ω ∈ matchesOn A I) {a : Stub n} (ha : a ∉ used A I) :
    mate ω a ∈ pool A I a := by
  refine mem_pool.mpr ⟨mate_ne _ _,fun hu => ha ?_⟩
  simpa using mate_used h hu

end
end PaperMath.Graph
