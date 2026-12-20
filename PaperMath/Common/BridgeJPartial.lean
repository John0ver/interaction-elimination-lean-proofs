module

public import PaperMath.Common.BridgeJConstant
public import PaperMath.Common.BridgeAcquisition

/-! J.7, final paragraph. Simultaneous bounds for both geometric scores and all three infima, with an actual witness for every sufficiently large width. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation BCH Filter RankLesson
variable {R t h : ℕ} {ρ : Type*}

namespace Full

theorem one_eighth (W : Workflow (Fin R) ρ 1) (hd : W.δ = 1/8) :
    (R:ℝ)/3 ≤ acquisition R W.L ∧
    acquisition R W.L ≤ W.phi + acquisition R W.L ∧
    W.phi + acquisition R W.L ≤ W.psi + acquisition R W.L ∧
    W.psi + acquisition R W.L ≤ 2*R := by
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos hd.le
  have hL' : W.L ≤ 3 := by
    rw [Workflow.L,hd,show (1:ℝ)/(1/8)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hp := W.phi_pos
  have hψ : W.psi ≤ R := by
    rw [Workflow.psi,OneBlock.psi]
    simpa using geometricG_le_card (rowSpace W.M)
  refine ⟨(div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith : 0 < W.L)
      hL').trans (acq_floor R hL).2,le_add_of_nonneg_left hp.le,
    add_le_add (E1Upper.phi_le_workflowG _ _) le_rfl,?_⟩
  have h : acquisition R W.L ≤ R := by
    rw [acquisition,div_le_iff₀ (by linarith)]
    have hu : Real.log (W.L+1) ≤ W.L := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < W.L+1 by linarith)]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  linarith

/-- For every sufficiently large width there is a concrete one-block
record and matched prices. Both putative additive formulas stay linear
while all three actual infima have order R log R. -/
theorem partial_family (D : ℝ) (hD : 0 < D) :
    ∀ᶠ r : ℕ in atTop, ∃ (C : Code r) (W : Workflow (Fin r) (Fin C.h) 1),
      W.M = C.H ∧ W.δ = 1/8 ∧ W.Matched ∧ W.γ = 1 ∧
      (W.M.rank:ℝ) ≤ (r:ℝ)^((3:ℝ)/4) ∧
      W.phi ≤ W.psi ∧ W.psi ≤ 4*residualScale r ∧
      (r:ℝ)/3 ≤ W.phi + acquisition r W.L ∧
      W.phi + acquisition r W.L ≤ W.psi + acquisition r W.L ∧
      W.psi + acquisition r W.L ≤ 2*r ∧
      D * W.γ * (W.psi + acquisition r W.L) < (classes W).ad ∧
      (1/4:ℝ) / (384 * Real.log 7) * W.γ * r * Real.log r ≤ (classes W).ad ∧
      (classes W).ad ≤ (classes W).pre ∧ (classes W).pre ≤ (classes W).lin ∧
      (classes W).lin ≤ 128 * W.γ * r * Real.log r := by
  filter_upwards [Code.rank_eventually,eventually_large (by norm_num : (0:ℝ)<1/4),
    partial_obstruction D hD] with r hc hr hb
  obtain ⟨C⟩ := code_exists r
  let W : Workflow (Fin r) (Fin C.h) 1 := {
    M := C.H, stage := fun _ => 0
    nonempty := by intro j; rw [OneBlock.width,Fintype.card_fin]; have := hr.1; omega
    large := by simpa using hr.1
    p := fun _ => 1/4, noise := by intro i; norm_num
    δ := 1/8, δpos := by norm_num
    γ := 1, γpos := by norm_num
    w := 1/2, wpos := by norm_num }
  have hd : W.δ = 1/8 := rfl
  have hm : W.M = C.H := rfl
  have hp : W.Matched := by
    change (1:ℝ)/2 ≤ 1/2 * Real.log (1/(1/8)) ∧ 1/2 * Real.log (1/(1/8)) ≤ 2*1
    rw [show (1:ℝ)/(1/8)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
    constructor <;> linarith [two_thirds_lt_log_two,Real.log_two_lt_d9]
  obtain ⟨hrank,hf,hg⟩ := hc C
  obtain ⟨ha,ha',ha'',ha'''⟩ := one_eighth W hd
  have he : (W.M.rank:ℝ) ≤ (r:ℝ)^(1-(1:ℝ)/4) := hrank
  refine ⟨C,W,hm,hd,hp,rfl,?_,?_,?_,ha.trans ha',ha'',ha''',hb C W hm hd hp,
    Bridge.appendix_J45 (by norm_num) hr he hd hp⟩
  · rw [show (3:ℝ)/4 = 1-(1:ℝ)/4 by norm_num]
    exact he
  · rw [Workflow.phi,Workflow.psi,OneBlock.phi,OneBlock.psi,hm]
    exact hf
  · rw [Workflow.psi,OneBlock.psi,hm]
    exact hg

end Full

end
end PaperMath.Bridge
