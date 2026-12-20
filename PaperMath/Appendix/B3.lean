module

public import PaperMath.Common.InteractiveAccounting
public import PaperMath.Common.InteractiveNumerics
public import PaperMath.Appendix.BPositiveFee
public import PaperMath.Appendix.D2

/-! Proposition B.3 (final PDF pp. 27–29). The geometric converse has no
nullity threshold and allows arbitrary private probability spaces. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory SignatureCounting Interactive RetainedAccounting
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}

theorem blocks_le_phi (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) : (m:ℝ) ≤ workflowPhi M stage := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ =>
    one_le_geometricF (stageKnowledge (rowSpace M) stage j.val) (hr j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

theorem first_index (stage : ι → Fin m) (hr : ∀ j, 1 ≤ stageWidth stage j) (hm : 0 < m) :
    ∃ i, (stage i).val = 0 := by
  let j : Fin m := ⟨0,hm⟩
  have h : 0 < Fintype.card {i // (stage i).val = j.val} := hr j
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h
  exact ⟨i.val,i.property⟩

namespace Experiment.Ledger
variable [MeasurableSpace A] [MeasurableSpace E] {X : Experiment ι ρ A E m} (C : X.Ledger)
  {w γ K δ : ℝ}

/-- B.20–B.33, with the numerical cutoff, likelihood and posterior bound
derived from the same actual budget and residual smallness. -/
theorem low_fee_contradiction (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hm : 0 < m)
    (hmΦ : (m:ℝ) ≤ workflowPhi X.M X.stage)
    (hhalf : workflowPhi X.M X.stage/2 < Real.log (1/δ))
    (hk : 1/16 < K/γ) (hlo : K/γ < workflowPhi X.M X.stage/16384) : False := by
  let ℓ := cutoff (K/γ)
  let M := countBound ℓ m
  let g := eventMass (X.retained ℓ)
  have hL0 : 0 < Real.log (1/δ) := (Real.log_pos (by norm_num)).trans_le hL
  have hK0 : 0 ≤ K := by
    have h : 0 < K/γ := by linarith
    exact ((div_pos_iff_of_pos_right hg).mp h).le
  have hg' : 1/2 < g := (C.appendix_B21 hw hg hK hd hL hrisk hm hk).2
  have hg0 : 0 < g := by linarith
  obtain ⟨hΦ,he⟩ := appendix_B25 hk hlo
  have hM : Real.log M < workflowPhi X.M X.stage / 50 :=
    appendix_B26 (cutoff_bounds hk).1 he hmΦ hΦ
  obtain ⟨ha,hb,hc,hd'⟩ := appendix_B27 hM hΦ hhalf
  have hheight := (appendix_B28 (bound_pos ℓ m) hd (ha.trans (hb.trans (hc.trans hd')))).2
  have ht := positive_height hL0 hheight.le
  have hf (x) := C.prefix_integrable hw hg.le hK x (m-1) le_rfl
  exact Interactive.appendix_B33 hΦ hk hlo hM hg'
    (retained_scaled hw hg hK0 hprice hg' ht hheight.le (C.appendix_B29 hw hg hK ℓ))
    (X.appendix_B32 hd hrisk hf ℓ ht hg0)

/-- B.18, with the explicit universal constant 2⁻¹⁴. -/
theorem appendix_B3 (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ))
    (hΦ : workflowPhi X.M X.stage ≤ Real.log (1/δ) + 2 * workflowTker X.M X.stage) :
    γ * workflowPhi X.M X.stage / 2^14 ≤ K := by
  have hm := (D2.block_count_bounds X.stage hr (by omega)).1
  have h17 := log_seventeen_le hR hL
  obtain ⟨i,hi⟩ := first_index X.stage hr hm
  obtain ⟨hk1,hk2⟩ := C.appendix_B19 hw hg hK hd h17 hrisk hprice i hi
  have hk := hk2.trans_le hk1
  by_cases ht : workflowPhi X.M X.stage / 4 ≤ workflowTker X.M X.stage
  · have hb := (C.appendix_B1 hR hw hg hK hd hL hrisk).2 hprice
    have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
    have h0 := workflowTker_nonneg X.M X.stage
    apply le_trans _ hb
    have hpre : γ * workflowPhi X.M X.stage / 2^14 ≤ γ * workflowTker X.M X.stage / 4096 := by
      linarith only [mul_le_mul_of_nonneg_left ht hg.le]
    exact hpre.trans (div_le_div_of_nonneg_left (mul_nonneg hg.le h0)
      (by positivity) (by linarith [BSC.log_seven_lt_two]))
  · by_contra! h
    have hlo : K/γ < workflowPhi X.M X.stage / 16384 := by
      rw [div_lt_iff₀ hg]
      linarith
    exact C.low_fee_contradiction hw hg hK hd h17 hrisk hprice hm
      (blocks_le_phi X.M X.stage hr) (by linarith) hk hlo

end Experiment.Ledger
end
end PaperMath.Observation
