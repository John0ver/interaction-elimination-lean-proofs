module

public import PaperMath.Common.PrivateModel
public import PaperMath.Common.DesignSingleton
public import PaperMath.Common.BridgeNoLesson

/-! H.10 with arbitrary positive prices and a zero matrix. Actual protocols yield exact equality, including unequal block sizes. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

open Fees Fees.Workflow BoundedBlock
variable {W : Workflow ι ρ m}

theorem null_scale (hM : W.M = 0) (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    (classes W).ad = (classes W).pre ∧ (classes W).pre = (classes W).lin ∧
    W.w * W.L / (2 * Real.log 7) * Fintype.card ι ≤ (classes W).ad ∧
    (classes W).lin ≤ 200 * W.w * Fintype.card ι * W.L := by
  let n := samples (Fintype.card ι) W.δ
  obtain ⟨he,hn⟩ := logarithmic_samples W.large W.δpos hl
  obtain ⟨hk,hf⟩ := Majority.feasible W n (samples_pos _ _) he
  have h := Strategy.linear_mem _ hk (Majority.empty W n)
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
  have hL : Real.log 17 ≤ W.L :=
    (Real.log_le_log (by norm_num) (by linarith : (17:ℝ) ≤ Fintype.card ι + 1)).trans hl
  have hv : worst (Majority.lesson W n).policy.fees ≤ 200 * W.w * Fintype.card ι * W.L := by
    refine (worst_le _).mpr fun x b => (hf x b).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
      W.wpos.le).trans_eq (by unfold L; ring)
  obtain ⟨ha,hb⟩ := (contains hM).equal hM
    ⟨_,(classes W).initial_ongoing ((classes W).linear_initial h)⟩
  obtain ⟨hd,_,_,hc⟩ := bounds (fun _ Z => Z.null_lower hM hL) h hv
  exact ⟨ha,hb,hd,hc⟩

theorem appendix_H10 (hM : W.M = 0) (hl : (Fintype.card ι:ℝ) ≤ W.L) :
    W.phi = Fintype.card ι ∧ W.psi = Fintype.card ι ∧
    (classes W).ad = (classes W).pre ∧ (classes W).pre = (classes W).lin ∧
    W.w * W.L / (2 * Real.log 7) * Fintype.card ι ≤ (classes W).ad ∧
    (classes W).lin ≤ 200 * W.w * Fintype.card ι * W.L := by
  have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < Fintype.card ι + 1)
  exact ⟨(null_geometry hM).1,(null_geometry hM).2,null_scale hM (by linarith)⟩

theorem null_normalize (hM : W.M = 0) (hl : (Fintype.card ι:ℝ) ≤ W.L) :
    (W.w * W.L / W.γ) / (2 * Real.log 7) ≤ (classes W).ad / (W.γ * W.phi) ∧
    (classes W).lin / (W.γ * W.psi) ≤ 200 * (W.w * W.L / W.γ) := by
  obtain ⟨hf,hg,_,_,h1,h2⟩ := appendix_H10 hM hl
  have hγ := W.γpos
  have hr : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by have := W.large; omega)
  rw [hf,hg,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact le_trans (by field_simp; ring_nf; exact le_rfl) h1
  · exact h2.trans (by field_simp; ring_nf; exact le_rfl)

end
end PaperMath.Bridge.Private
