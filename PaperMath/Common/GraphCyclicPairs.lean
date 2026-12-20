module

public import PaperMath.Common.GraphEncode

/-! L.5. A cyclic choice is the set of its prescribed stub pairs in both orientations, with no initial slot or ordering retained. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

namespace Cyclic

abbrev Pairs (n : ℕ) := Finset (Stub n × Stub n)
def pairAt (ω : Sample n) (d : Slot n) := (ω d,ω (flipSlot d))
def pairSet (ω : Sample n) (F : Edges (4*n)) :=
  (F ×ˢ (Finset.univ : Finset Bool)).image (pairAt ω)

def possible (n j : ℕ) : Finset (Pairs n) :=
  Finset.univ.biUnion fun ω : Sample n => (cycles (sampleMat ω) j).image (pairSet ω)

variable {j : ℕ}

theorem possible_iff {P : Pairs n} : P ∈ possible n j ↔
    ∃ (ω : Sample n) (F : Edges (4*n)), Circuit (sampleMat ω) F ∧ F.card = j ∧
      pairSet ω F = P := by
  simp [possible,mem_cycles,and_assoc]

theorem pairSet_card (ω : Sample n) (F : Edges (4*n)) :
    (pairSet ω F).card = 2*F.card := by
  have hi : Function.Injective (pairAt ω) := fun _ _ h => ω.injective (congrArg Prod.fst h)
  rw [pairSet,Finset.card_image_of_injective _ hi,Finset.card_product]
  simp [Nat.mul_comm]

def codePair (c : Code n j) (d : Fin j × Bool) :=
  (spec c d,spec c (d.1,!d.2))

def codeSet (c : Code n j) : Pairs n := Finset.univ.image (codePair c)

theorem codePair_eq {ω : Sample n} {c : Code n j} (hc : c ∈ realized ω j)
    (d : Fin j × Bool) : codePair c d = pairAt ω (directed (decode ω c) d) := by
  obtain ⟨i,b⟩ := d
  have ht : ω (flipSlot (decode ω c i)) = spec c (i,true) := (mem_realized.mp hc).2 i
  have hf : ω (decode ω c i) = spec c (i,false) := ω.apply_symm_apply _
  cases b <;> simp only [codePair,pairAt,directed,flip_flip,ht,hf] <;> rfl

theorem directed_image (f : Fin j → Slot n) :
    Finset.univ.image (directed f) = orbitEdges f ×ˢ (Finset.univ : Finset Bool) := by
  ext d
  rw [Finset.mem_image,Finset.mem_product,orbitEdges,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,b⟩,_,rfl⟩
    exact ⟨⟨i,Finset.mem_univ _,by cases b <;> rfl⟩,Finset.mem_univ _⟩
  · rintro ⟨⟨i,_,hi⟩,_⟩
    by_cases h : (f i).2 = d.2
    · exact ⟨(i,false),Finset.mem_univ _,Prod.ext hi h⟩
    · have h' : (!(f i).2) = d.2 := by
        generalize (f i).2 = x at *
        generalize d.2 = y at *
        cases x <;> cases y <;> simp_all
      exact ⟨(i,true),Finset.mem_univ _,Prod.ext hi h'⟩

theorem codeSet_eq {ω : Sample n} {c : Code n j} (hc : c ∈ realized ω j) :
    codeSet c = pairSet ω (orbitEdges (decode ω c)) := by
  rw [pairSet,← directed_image,Finset.image_image,codeSet]
  exact Finset.image_congr (fun d _ => codePair_eq hc d)

end Cyclic

end
end PaperMath.Graph
