module

public import PaperMath.Common.GraphOrder
public import PaperMath.Common.GraphCycles
public import PaperMath.Common.GraphPorts

/-! L.6. Every marked circuit can be recovered from one realizable cyclic sequence of turns. The first turn records the incoming stub after traversing the marked edge. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {j : ℕ}

def directed (f : Fin j → Slot n) : Fin j × Bool → Slot n
  | (i,false) => f i
  | (i,true) => flipSlot (f i)

theorem directed_injective {f : Fin j → Slot n} (hi : Function.Injective (fun i => (f i).1)) :
    Function.Injective (directed f) := by
  rintro ⟨i,b⟩ ⟨k,c⟩ he
  have hik : i = k := by
    apply hi
    have hx := congrArg Prod.fst he
    cases b <;> cases c <;> exact hx
  subst k
  cases b <;> cases c
  · rfl
  · exact (flip_ne (f i) he.symm).elim
  · exact (flip_ne (f i) he).elim
  · rfl

def decode (ω : Sample n) (c : Code n j) : Fin j → Slot n :=
  fun i => ω.symm (spec c (i,false))

theorem encode_orbit (ω : Sample n) (f : Fin j → Slot n)
    (hi : Function.Injective (fun i => (f i).1))
    (hc : ∀ i, (ω (flipSlot (f i))).1 = (ω (f (finRotate j i))).1) :
    ∃ c ∈ realized ω j, decode ω c = f := by
  have hn (i : Fin j) : ω (flipSlot (f i)) ≠ ω (f (finRotate j i)) := by
    intro he
    have h : (i,true) = (finRotate j i,false) :=
      directed_injective hi (ω.injective he)
    have hb := congrArg Prod.snd h
    cases hb
  let c : Code n j := fun i =>
    turn (ω (flipSlot (f i))) (ω (f (finRotate j i))) (hc i) (hn i)
  have hs : spec c = ω ∘ directed f := by
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> simp only [spec,c,directed,incoming_turn,outgoing_turn,
      Equiv.apply_symm_apply,Function.comp_apply]
  refine ⟨c,mem_realized.mpr ⟨?_,?_⟩,?_⟩
  · rw [hs]
    exact ω.injective.comp (directed_injective hi)
  · intro i
    simp [hs,directed]
  · funext i
    simp [decode,hs,directed]

theorem flags_le (ω : Sample n) (j : ℕ) [NeZero j] :
    2*j*(cycles (sampleMat ω) j).card ≤ (realized ω j).card := by
  let readFlag : Code n j → Edges (4*n) × Slot n :=
    fun c => (orbitEdges (decode ω c),decode ω c 0)
  have h : flags (sampleMat ω) j ⊆ (realized ω j).image readFlag := by
    rintro ⟨F,d⟩ hFd
    obtain ⟨⟨hc,hj⟩,hd⟩ := mem_flags.mp hFd
    obtain ⟨f,h0,hf,hi,hl⟩ := hc.sequence hd hj
    obtain ⟨c,hr,hc'⟩ := encode_orbit ω f hi hl
    exact Finset.mem_image.mpr ⟨c,hr,by simp [readFlag,hc',h0,hf]⟩
  rw [← flags_card]
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem cycle_sum (hj : 2*j ≤ n) [NeZero j] (hn : 0 < n) :
    2*j * (∑ ω : Sample n, (cycles (sampleMat ω) j).card) ≤
      Fintype.card (Sample n) * 14^j := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun ω _ => flags_le ω j)).trans (total_codes hj hn)

end
end PaperMath.Graph
