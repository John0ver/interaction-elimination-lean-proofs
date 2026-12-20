module

public import PaperMath.Common.GraphCyclicCount
public import PaperMath.Appendix.L2

/-! L.5–L.6. Compute the probability of each possible set of pairs, then sum over unmarked choices. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

namespace Cyclic
variable {j : ℕ} {P : Pairs n}

def occurs (P : Pairs n) (ω : Sample n) := ∀ a ∈ P, mate ω a.1 = a.2

theorem occurs_iff (c : Code n j) (ω : Sample n) :
    occurs (codeSet c) ω ↔ ω ∈ matchesOn (spec c) Finset.univ := by
  rw [mem_matches]
  constructor
  · intro h i _
    exact h _ (Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,rfl⟩)
  · intro h a ha
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp ha
    have hi := h i (Finset.mem_univ _)
    cases b
    · exact hi
    · change mate ω (spec c (i,true)) = spec c (i,false)
      rw [← hi,mate_mate]

theorem specified_probability [NeZero j] (hp : P ∈ possible n j) (hj : 2*j ≤ n)
    (hn : 0 < n) :
    ((Finset.univ.filter (occurs P)).card:ℝ)/Fintype.card (Sample n) =
      1 / (pairDenom n j:ℝ) ∧
    1 / (pairDenom n j:ℝ) ≤ 1 / (4*(n:ℝ))^j := by
  have hpos : 0 < P.card := by
    obtain ⟨ω,F,hc,_,rfl⟩ := possible_iff.mp hp
    rw [pairSet_card]
    exact Nat.mul_pos (by decide) (Finset.card_pos.mpr hc.1)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨c,rfl,_,hi⟩ := mark_code hp ha
  have he : Finset.univ.filter (occurs (codeSet c)) = matchesOn (spec c) Finset.univ := by
    ext ω
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,occurs_iff]
  rw [he]
  simpa only [Finset.card_univ,Fintype.card_fin] using matching_probability hi Finset.univ hn
    (by simpa)

theorem pairSet_injective (ω : Sample n) : Function.Injective (pairSet ω) := by
  have hi : Function.Injective (pairAt ω) := fun _ _ h => ω.injective (congrArg Prod.fst h)
  intro F G h
  have hh := Finset.image_injective hi h
  ext e
  have he := Finset.ext_iff.mp hh (e,false)
  simpa using he

theorem count_occurrences (ω : Sample n) (j : ℕ) :
    (cycles (sampleMat ω) j).card ≤ ((possible n j).filter (fun P => occurs P ω)).card := by
  rw [← Finset.card_image_of_injective _ (pairSet_injective ω)]
  apply Finset.card_le_card
  intro P hP
  obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hc,hj⟩ := mem_cycles.mp hF
  refine Finset.mem_filter.mpr ⟨possible_iff.mpr ⟨ω,F,hc,hj,rfl⟩,?_⟩
  intro a ha
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ha
  exact mate_slot ω d

theorem expected_choices [NeZero j] (hj : 2*j ≤ n) (hn : 0 < n) :
    (∑ ω : Sample n, ((cycles (sampleMat ω) j).card:ℝ)) / Fintype.card (Sample n) ≤
      (possible n j).card * (1 / (pairDenom n j:ℝ)) ∧
    (possible n j).card * (1 / (pairDenom n j:ℝ)) ≤ (14:ℝ)^j / (2*j) := by
  have he : (∑ ω : Sample n, ((possible n j).filter (fun P => occurs P ω)).card) =
      ∑ P ∈ possible n j, (Finset.univ.filter (occurs P)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  constructor
  · have hb := Finset.sum_le_sum (s := Finset.univ) (fun (ω : Sample n) _ => count_occurrences ω j)
    rw [he] at hb
    rw [← Nat.cast_sum]
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)).trans_eq
    rw [Nat.cast_sum,Finset.sum_div]
    rw [Finset.sum_congr (rfl : possible n j = possible n j) (fun P hP => (specified_probability hP hj hn).1)]
    simp
  · have hden : 1 / (pairDenom n j:ℝ) ≤ 1 / (4*(n:ℝ))^j := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast pairDenom_lower hj
    apply (mul_le_mul (cyclic_bound n j) hden (by positivity) (by positivity)).trans_eq
    have hj' : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
    rw [show (8*7:ℝ) = 4*14 by norm_num,mul_pow,mul_pow]
    field_simp

end Cyclic

end
end PaperMath.Graph
