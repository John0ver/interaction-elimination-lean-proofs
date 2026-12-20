module

public import PaperMath.Common.GraphVolume

/-! L.26–L.33. Exact size of the Hamming ball, rounding before Markov, and the large confidence branch. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {δ : ℝ}

theorem small_card_exact (r t : ℕ) : (smallWords r t).card = volume r t := by
  let F := fun k => (Finset.univ : Edges r).powersetCard k
  have hd : (Finset.range (t+1) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  have he : (smallWords r t).image supp = (Finset.range (t+1)).biUnion F := by
    ext S
    constructor
    · intro hS
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_biUnion.mpr ⟨wt x,Finset.mem_range.mpr (Nat.lt_succ_of_le
        (mem_smallWords.mp hx)),Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
    · intro hS
      obtain ⟨i,hi,hs⟩ := Finset.mem_biUnion.mp hS
      have hc := (Finset.mem_powersetCard.mp hs).2
      have ht := Finset.mem_range.mp hi
      refine Finset.mem_image.mpr ⟨ind S,mem_smallWords.mpr ?_,supp_ind S⟩
      change (supp (ind S)).card ≤ t
      rw [supp_ind,hc]
      omega
  rw [← Finset.card_image_of_injective _ ResidualChecks.binarySupport_injective,
    show binarySupport = (supp : Bits r → Edges r) from rfl,he,Finset.card_biUnion hd]
  simp [F,volume,Finset.card_powersetCard]

theorem radius_rounding (hd : 0 < δ) (he : δ ≤ 1/8) (r : ℕ) :
    8*r*qbar δ ≤ 2*r/(2:ℝ)^128 ∧ 2*r/(2:ℝ)^128 ≤ (r:ℝ)/4 ∧
    (radius r δ:ℝ) < 1 + 8*r*qbar δ := by
  have hq : (3:ℝ) ≤ Correction.precision δ := by exact_mod_cast (Correction.precision_spec hd he).1
  have hh : 8*qbar δ ≤ 2/(2:ℝ)^128 := by
    rw [qbar,mul_one_div,div_le_div_iff₀ (invRate_pos _) (by positivity)]
    unfold invRate
    linarith
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)]
  · linarith only [Nat.cast_nonneg (α := ℝ) r]
  · have hp := qbar_pos δ
    rw [add_comm]
    exact Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(r:ℝ)*qbar δ)

theorem volume_branch (hd : 0 < δ) (he : δ ≤ 1/8) (hr : 1 ≤ r)
    (hs : (r:ℝ)-1 ≤ Real.log (1/δ)) :
    8*r*qbar δ ≤ 8/(2:ℝ)^128 ∧ 8/(2:ℝ)^128 < 1 ∧
    radius r δ = 1 ∧ extra r (radius r δ) ≤ 4+BCH.ell r := by
  have hq := (Correction.precision_spec hd he).2.1
  have ha := radius_one hd he hr hs
  refine ⟨?_,by norm_num,ha,by rw [ha]; exact extra_one r⟩
  rw [qbar,mul_one_div,div_le_div_iff₀ (invRate_pos _) (by positivity)]
  unfold invRate
  linarith

end
end PaperMath.Graph
