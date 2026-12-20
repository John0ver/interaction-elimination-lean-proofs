module

public import PaperMath.Common.OddMajority
public import PaperMath.Common.FixedParameters

/-! The k ≤ 4 case in F.7. The zero-bit majority construction
only needs logarithmic confidence for the upper direction. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open BoundedBlock Observation
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)
local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (Block stage j) :=
  Classical.decEq _

set_option maxHeartbeats 800000 in
theorem logarithmic_majority (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    let n := samples (Fintype.card ι) W.δ
    (∀ u : Record W.stage n, (calls W.stage n u:ℝ) ≤ 200 * Fintype.card ι * W.L) ∧
    (∀ x : ι → ZMod 2, (∑ u, law W.stage W.p x n u *
      if ∃ j, u.2 j = false then 1 else 0) ≤ W.δ) ∧
    (∀ x : ι → ZMod 2, (∑ u, law W.stage W.p x n u *
      if output W.stage n u = x then 0 else 1) ≤ W.δ) ∧
    worst (majorityProfile W.stage W.p W.δ W.w) ≤
      200 * W.w * Fintype.card ι * W.L := by
  let n := samples (Fintype.card ι) W.δ
  have h0 (i) : 0 ≤ W.p i := by linarith [(W.noise i).1]
  have h1 (i) : W.p i ≤ 3/8 := (W.noise i).2
  obtain ⟨he,hn⟩ := logarithmic_samples W.large W.δpos hl
  have hc (u : Record W.stage n) : (calls W.stage n u:ℝ) ≤ 200 * Fintype.card ι * W.L := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr (calls_le_cap W.stage n u)
    rw [Nat.cast_mul] at ht
    apply ht.trans
    exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans_eq (by ring)
  refine ⟨hc,?_,fun x => (output_error_le _ _ h0 h1 x _ (samples_pos _ _)).trans he,?_⟩
  · intro x
    have hs := (chain_error_le W.stage W.p h0 h1 x n (samples_pos _ _)).trans he
    rw [law_expect]
    convert hs using 1
    apply congrArg (FiniteStageChain.expect (blockLaw W.stage W.p x n))
    funext s
    dsimp only [FiniteStageChain.failed,feedbackArray,n]
    congr 1
  · apply (worst_le _).mpr
    intro x _
    have hnon := law_nonneg W.stage W.p h0 (fun i => by linarith [h1 i]) x n
    unfold majorityProfile
    calc
      _ ≤ ∑ u, law W.stage W.p x n u * (W.w * (200 * Fintype.card ι * W.L)) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hc u) W.wpos.le) (hnon u)
      _ = _ := by rw [← Finset.sum_mul,law_sum,one_mul]; ring

theorem narrow_majority (hk : ∀ j, stageWidth W.stage j ≤ 4)
    (hp : W.Matched) (hr : W.Regime) :
    let f := majorityProfile W.stage W.p W.δ W.w
    worst f ≤ 1600 * W.γ * W.phi ∧ worst f ≤ 1600 * W.γ * W.psi := by
  have hc := (W.logarithmic_majority (regime_log_bound hr)).2.2.2
  have h := D2.bounded_width_geometry W.M W.stage W.nonempty hk
  have he := mul_le_mul_of_nonneg_right hp.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  have ht : worst (majorityProfile W.stage W.p W.δ W.w) ≤ 1600 * W.γ * W.phi := by
    linarith only [hc,he,mul_le_mul_of_nonneg_left h W.γpos.le]
  exact ⟨ht,ht.trans (mul_le_mul_of_nonneg_left W.phi_le_psi
    (mul_nonneg (by norm_num) W.γpos.le))⟩

end
end PaperMath.Fees.Workflow
