module

public import PaperMath.Common.GraphTuning
public import PaperMath.Common.GraphEdges
public import PaperMath.Common.CheckVolume

/-! L.31–L.32. Count all competitors up to the radius, with zero included. Four additional binary check bits give at most 1/16 collision probability. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def volume (r t : ℕ) := ∑ j ∈ Finset.range (t+1), r.choose j
def extra (r t : ℕ) := Nat.clog 2 (16*volume r t)
def smallWords (r t : ℕ) := Finset.univ.filter fun x : Bits r => wt x ≤ t

@[simp] theorem mem_smallWords {x : Bits r} {t : ℕ} : x ∈ smallWords r t ↔ wt x ≤ t := by
  simp [smallWords]

theorem small_card (r t : ℕ) : (smallWords r t).card ≤ volume r t := by
  let S := (Finset.range (t+1)).biUnion fun k => (Finset.univ : Edges r).powersetCard k
  have hs : (smallWords r t).image supp ⊆ S := by
    intro F hF
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hF
    exact Finset.mem_biUnion.mpr ⟨wt x,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (mem_smallWords.mp hx)),Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  have he := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ ResidualChecks.binarySupport_injective] at he
  apply he.trans
  apply Finset.card_biUnion_le.trans
  simp [volume,Finset.card_powersetCard]

theorem volume_pos (r t : ℕ) : 0 < volume r t := by
  have h : volume r t = Correction.volume r t + 1 := (Correction.volume_add _ _).symm
  omega

theorem volume_bound {t : ℕ} (ht : 1 ≤ t) (hr : t ≤ r) :
    (volume r t:ℝ) ≤ (Real.exp 1 * r/(t:ℝ))^t := Correction.appendix_J12 ht hr

theorem volume_cube {t : ℕ} (ht : t ≤ r) : volume r t ≤ 2^r := by
  have hs := Finset.sum_le_sum_of_subset (f := r.choose)
    (Finset.range_mono (Nat.succ_le_succ ht))
  exact hs.trans_eq (Nat.sum_range_choose r)

theorem extra_le {t : ℕ} (ht : t ≤ r) : extra r t ≤ r+4 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add,Nat.mul_comm (2^r)]
  exact Nat.mul_le_mul_left 16 (volume_cube ht)

theorem extra_eq (r t : ℕ) : extra r t = ⌈Real.logb 2 (16*(volume r t:ℝ))⌉₊ := by
  rw [show 16*(volume r t:ℝ) = (((16*volume r t:ℕ)):ℝ) by simp,
    show (2:ℝ) = ((2:ℕ):ℝ) by rfl,Real.natCeil_logb_natCast]
  rfl

theorem extra_one (r : ℕ) : extra r 1 ≤ 4+BCH.ell r := by
  have hv : volume r 1 = r+1 := by simp [volume,Finset.sum_range_succ,Nat.add_comm]
  rw [extra,hv,Nat.clog_le_iff_le_pow (by decide),pow_add]
  exact Nat.mul_le_mul_left 16 (Nat.le_pow_clog (by decide : 1 < 2) (r+1))

theorem checks_survival (r t : ℕ) : (volume r t:ℝ)*(1/2:ℝ)^extra r t ≤ 1/16 := by
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,mul_comm]
  exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (16*volume r t))

end
end PaperMath.Graph
