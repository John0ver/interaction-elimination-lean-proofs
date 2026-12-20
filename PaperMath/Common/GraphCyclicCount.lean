module

public import PaperMath.Common.GraphCyclicPairs

/-! L.5. Mark one of the 2j directed stub pairs on each possible circuit, and forget the mark when counting the unrooted choices. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

namespace Cyclic
variable {j : ℕ} [NeZero j]

def marked (n j : ℕ) : Finset (Pairs n × (Stub n × Stub n)) :=
  (possible n j).biUnion (fun P => ({P} : Finset (Pairs n)) ×ˢ P)

omit [NeZero j] in
theorem marked_card (n j : ℕ) :
    (marked n j).card = 2*j*(possible n j).card := by
  unfold marked
  rw [Finset.card_biUnion,mul_comm (2*j)]
  · apply Finset.sum_const_nat
    intro P hP
    obtain ⟨ω,F,_,hf,rfl⟩ := possible_iff.mp hP
    rw [Finset.card_product,Finset.card_singleton,one_mul,pairSet_card,hf]
  · intro P _ Q _ hne
    apply Finset.disjoint_left.mpr
    intro m hm hm'
    have h := Finset.mem_singleton.mp (Finset.mem_product.mp hm).1
    have h' := Finset.mem_singleton.mp (Finset.mem_product.mp hm').1
    exact hne (h.symm.trans h')

theorem mark_code {P : Pairs n} {a : Stub n × Stub n} (hp : P ∈ possible n j)
    (ha : a ∈ P) : ∃ c : Code n j, codeSet c = P ∧ codePair c (0,false) = a ∧
      Function.Injective (spec c) := by
  obtain ⟨ω,F,hc,hj,rfl⟩ := possible_iff.mp hp
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨f,h0,hF,hi,hs⟩ := hc.sequence (Finset.mem_product.mp hd).1 hj
  obtain ⟨c,hr,he⟩ := encode_orbit ω f hi hs
  refine ⟨c,?_,?_,(mem_realized.mp hr).1⟩
  · rw [codeSet_eq hr,he,hF]
  · rw [codePair_eq hr,he,directed,h0]

theorem possible_count (n j : ℕ) [NeZero j] :
    2*j * (possible n j).card ≤ n^j * (8*7)^j := by
  let h : Code n j → Pairs n × (Stub n × Stub n) :=
    fun c => (codeSet c,codePair c (0,false))
  have hs : marked n j ⊆ Finset.univ.image h := by
    rintro ⟨P,a⟩ hpa
    obtain ⟨Q,hQ,hqa⟩ := Finset.mem_biUnion.mp hpa
    obtain ⟨he,ha⟩ := Finset.mem_product.mp hqa
    have hp : P = Q := Finset.mem_singleton.mp he
    subst Q
    obtain ⟨c,hc,ha',_⟩ := mark_code hQ ha
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,Prod.ext hc ha'⟩
  rw [← marked_card]
  apply ((Finset.card_le_card hs).trans Finset.card_image_le).trans_eq
  rw [Finset.card_univ,code_card,← mul_pow]
  ring

theorem cyclic_bound (n j : ℕ) [NeZero j] :
    ((possible n j).card:ℝ) ≤ (n:ℝ)^j * (8*7:ℝ)^j / (2*j) := by
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast possible_count n j

end Cyclic

end
end PaperMath.Graph
