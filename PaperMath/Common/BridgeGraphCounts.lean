module

public import PaperMath.Common.BridgeGraphExactFee

/-! L.38–L.45 on the two private-bit views of each original ongoing model. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph JIsolation Observation MeasureTheory
variable {n r : ℕ} {W : Workflow (Fin r) (Fin n) 1} {f : Profile (Fin r)}

/-- Fix either initial bit and any nonzero kernel displacement. All
probabilities and unconditional counts come from this same model. -/
theorem equations_L38_L40 (P : Model W f) (b : Bool) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w*W.L) (x z : Bits r) (hz : W.M.mulVec z = 0) (hn : z ≠ 0) :
    let X := P.X b
    let C := P.C b
    let u := X.μ.real (X.G x 0)
    W.M.mulVec (x+z) = W.M.mulVec x ∧ 1-W.δ ≤ u ∧
    (∫ t in X.G x 0, (1/7:ℝ) ^ (∑ i ∈ supp z, C.queries x t i) ∂X.μ) ≤ W.δ ∧
    W.L/2 ≤ 7/8*(W.L - Real.log (8/7)) ∧
    7/8*(W.L - Real.log (8/7)) ≤ u * Real.log (u/W.δ) ∧
    u * Real.log (u/W.δ) ≤ Real.log 7 * ∑ i ∈ supp z, C.meanQueries x i ∧
    IsCertificate 0 (LinearMap.ker W.M.mulVecLin : Set (Bits r))
      (fun i => (2*Real.log 7/W.L)*C.meanQueries x i) ∧
    W.γ * mass W.M / (4*Real.log 7) ≤ W.w*W.L/(2*Real.log 7) * mass W.M ∧
    W.w*W.L/(2*Real.log 7) * mass W.M ≤ worst f := by
  let Z := P.view b
  have hd : differingCoordinates 0 z = supp z := by
    ext i
    simp [differingCoordinates,eq_comm]
  have hc := actual_kernel Z x z hz hn
  have hj := kernel_jensen Z he x z hz hn
  rw [hd] at hc hj
  exact ⟨by rw [Matrix.mulVec_add,hz,add_zero],
    Z.X.success_mass Z.reliable x 0 le_rfl,hc,hj.1,hj.2.1,hj.2.2,
    kernel_feasible Z he x,kernel_price Z he hp⟩

theorem equations_L41_L45 (P : Model W f) (b : Bool) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w*W.L) (hl : W.L ≤ r) :
    let c := (P.C b).uniformPaid
    let t := (P.C b).uniformReads
    let k := worst f / W.γ
    let y := 288*k/r
    (r:ℝ)/4 ≤ c+t ∧ (r:ℝ)/Real.log 7 * max (Real.log (r/(32*(c+1)))) 0 ≤ 16*t+1 ∧
    (c+t)/(2*W.L) ≤ k ∧ (r:ℝ)/(8*W.L) ≤ (c+t)/(2*W.L) ∧ 1/8 ≤ (r:ℝ)/(8*W.L) ∧
    c ≤ k ∧ t ≤ 2*W.L*k ∧ c+1 ≤ 9*k ∧ 16*t+1 ≤ 36*W.L*k ∧
    Real.log 7/8 < 1 ∧ max (Real.log (1/y)) 0 ≤ Real.log 7/8*W.L*y ∧
    acquisition r W.L / 576 ≤ k := by
  let Z := P.view b
  obtain ⟨hc,ht,_⟩ := averaged_counts Z he
  obtain ⟨ha,hb,_,hu,hv,hw,hx,hy⟩ := price_ratio Z he hp hl
  have hL : 0 < W.L := by linarith [show 2 ≤ W.L from Acquisition.log_eight W.δpos he]
  refine ⟨hc,ht,ha,hb,?_,hu,hv,hw,hx,by linarith [BSC.log_seven_lt_two],hy,?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [le_div_iff₀ W.γpos]
    linarith only [acquisition_price Z he hp hl]

end
end PaperMath.Bridge
