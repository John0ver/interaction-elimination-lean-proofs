module

public import PaperMath.Common.BoundedBlockExecution

/-! Proposition B.6, final PDF physical pages 31--34: the complete zero-bit
upper construction and B.57--B.58. The independent ongoing-protocol lower bound
B.39--B.56 is not claimed in this module. -/

@[expose] public section
namespace PaperMath
namespace BoundedBlock
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] {m : ℕ}
local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (Block stage j) := Classical.decEq _

/-- The legal fixed-linear zero-bit lesson works for every expert matrix. -/
theorem appendix_B6_zero_lesson {ρ : Type*} [Fintype ρ]
    (A : Matrix ρ ι (ZMod 2)) :
    Fintype.card (Fin 0) = 0 ∧
      ∀ x : ι → ZMod 2, (0 : Matrix (Fin 0) ρ (ZMod 2)).mulVec (A.mulVec x) = 0 := by
  constructor
  · rfl
  · intro x
    simp

set_option maxHeartbeats 800000 in
/-- B.6's actual zero-teaching-bit upper bound. No block-size restriction is
needed for this direction. All source observation counts and constants are kept.
The law depends on the hidden world; output/calls depend only on observations
and previous external complete-submission feedback. -/
theorem appendix_B6_upper (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (hR : 16 ≤ Fintype.card ι) {delta w gamma : ℝ} (hd : 0 < delta)
    (hL : 8 * Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta))
    (hw : 0 ≤ w) (hprice : w * Real.log (1 / delta) ≤ 2 * gamma) :
    let R := Fintype.card ι
    let L := Real.log (1 / delta)
    let n := samples R delta
    (∀ u : Record stage n, calls stage n u ≤ R * n) ∧
    (∀ u : Record stage n, (calls stage n u : ℝ) ≤ 56 * (R : ℝ) * L) ∧
    ∀ x : ι → ZMod 2,
      (∀ u, 0 ≤ law stage p x n u) ∧ (∑ u, law stage p x n u = 1) ∧
      FiniteStageChain.expect (blockLaw stage p x n)
        (fun s => if FiniteStageChain.failed (feedback stage x n) s then 1 else 0) ≤ delta ∧
      (∑ u, law stage p x n u * if output stage n u = x then 0 else 1) ≤ delta ∧
      (∑ u, law stage p x n u * (w * (calls stage n u : ℝ))) ≤ 112 * gamma * (R : ℝ) := by
  let R := Fintype.card ι
  let L := Real.log (1 / delta)
  let n := samples R delta
  have hR0 : (0 : ℝ) < R := by
    change (0 : ℝ) < Fintype.card ι
    exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hn : (n : ℝ) ≤ 56 * L :=
    (samples_bounds hR hd hL).2.2.1.trans (samples_bounds hR hd hL).2.2.2
  have hcalls (u : Record stage n) : (calls stage n u : ℝ) ≤ 56 * (R : ℝ) * L := by
    calc
      _ ≤ ((R * n : ℕ) : ℝ) := by exact_mod_cast calls_le_cap stage n u
      _ = (R : ℝ) * (n : ℝ) := by simp only [Nat.cast_mul]
      _ ≤ (R : ℝ) * (56 * L) := mul_le_mul_of_nonneg_left hn hR0.le
      _ = _ := by ring
  have he : (R : ℝ) * Real.exp (-(n : ℝ) / 32) ≤ delta := by
    have hh := (coordinate_error_bound hR hd hL).1.trans (coordinate_error_bound hR hd hL).2
    have hm := mul_le_mul_of_nonneg_left hh hR0.le
    have heq : (R : ℝ) * (delta / (R : ℝ)) = delta := by field_simp
    exact heq ▸ hm
  refine ⟨calls_le_cap stage n, hcalls, ?_⟩
  intro x
  have hlaw := law_nonneg stage p hp (fun i => by linarith [hp' i]) x n
  refine ⟨hlaw, law_sum stage p x n,
    (chain_error_le stage p hp hp' x n (samples_pos R delta)).trans he,
    (output_error_le stage p hp hp' x n (samples_pos R delta)).trans he, ?_⟩
  have hfee (u : Record stage n) : w * (calls stage n u : ℝ) ≤ 112 * gamma * (R : ℝ) := by
    calc
      _ ≤ w * (56 * (R : ℝ) * L) := mul_le_mul_of_nonneg_left (hcalls u) hw
      _ = 56 * (R : ℝ) * (w * L) := by ring
      _ ≤ 56 * (R : ℝ) * (2 * gamma) := mul_le_mul_of_nonneg_left hprice (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ u, law stage p x n u * (112 * gamma * (R : ℝ)) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hfee u) (hlaw u))
    _ = _ := by rw [← Finset.sum_mul, law_sum, one_mul]

/-- The complete-chain error event on the very same observable Record law.
This is the graph-law form used when combining the D.2 branches. -/
theorem appendix_B6_record_chain_risk (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8)
    (hR : 16 ≤ Fintype.card ι) {delta : ℝ} (hd : 0 < delta)
    (hL : 8 * Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta))
    (x : ι → ZMod 2) :
    let n := samples (Fintype.card ι) delta
    (∑ u : Record stage n, law stage p x n u *
      if ∃ j, u.2 j = false then 1 else 0) ≤ delta := by
  dsimp only
  let n := samples (Fintype.card ι) delta
  have h := (appendix_B6_upper stage p hp hp' hR hd hL
    (w := 0) (gamma := 0) (by norm_num) (by norm_num)).2.2 x
  have hc := h.2.2.1
  rw [law_expect]
  convert hc using 1
  apply congrArg (FiniteStageChain.expect (blockLaw stage p x n))
  funext s
  dsimp only [FiniteStageChain.failed, feedbackArray, n]
  congr 1

end
end BoundedBlock
end PaperMath
