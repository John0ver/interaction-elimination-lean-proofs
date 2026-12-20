module

public import PaperMath.Common.BridgePrice
public import PaperMath.Common.PrivateNull

/-! H.10. The two limiting price regimes for each of the three optima and the precise rounding interval. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Fees.PriceWindow Filter Topology


namespace Price

/-- The reference-scale ratio appearing in the proof after H.10. -/
theorem exact_rounding {L : ℝ} (hl : 2 < L) :
    1 < 1 / Real.log 2 ∧ 1 / Real.log 2 ≤ t L / L ∧
    t L / L ≤ 1 / Real.log 2 + 1/L ∧ 1 / Real.log 2 + 1/L < 2 := by
  have hp : 0 < L := by linarith
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h1 : 1 / Real.log 2 < 3/2 := (div_lt_iff₀ h2).mpr
    (by linarith [two_thirds_lt_log_two])
  refine ⟨(one_lt_div h2).mpr (by linarith [Real.log_two_lt_d9]),?_,?_,?_⟩
  · rw [le_div_iff₀ hp,div_mul_eq_mul_div,one_mul]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ hp,add_mul,div_mul_eq_mul_div,one_mul,div_mul_cancel₀ _ hp.ne']
    exact (Nat.ceil_lt_add_one (div_nonneg hp.le h2.le)).le
  · linarith [(one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) hl)]

variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

def normalized (W : Workflow ι ρ m) (k : Kind) :=
  optimum (menu W k) / (W.γ * (Fintype.card ι:ℝ))

theorem normalized_bounds (k : Kind) (hM : W.M = 0) (hl : (Fintype.card ι:ℝ) ≤ W.L) :
    (W.w * W.L / W.γ) / (2 * Real.log 7) ≤ normalized W k ∧
    normalized W k ≤ 200 * (W.w * W.L / W.γ) := by
  obtain ⟨hf,hg,ha,hb,_⟩ := Private.appendix_H10 hM hl
  have h := Private.null_normalize hM hl
  rw [hf,hg,ha,hb] at h
  cases k with
  | ongoing =>
    change _ ≤ (classes W).ad / _ ∧ (classes W).ad / _ ≤ _
    rw [ha,hb]; exact h
  | initial =>
    change _ ≤ (classes W).pre / _ ∧ (classes W).pre / _ ≤ _
    rw [hb]; exact h
  | linear => exact h

variable {I : Type*} {l : Filter I} {α σ : I → Type*} [∀ i, Fintype (α i)] {d : I → ℕ}
  (Y : ∀ i, Workflow (α i) (σ i) (d i))
  (hm : ∀ᶠ i in l, (Y i).M = 0)
  (hL : ∀ᶠ i in l, (Fintype.card (α i):ℝ) ≤ (Y i).L)

include hm hL in
theorem vanishing (k : Kind)
    (h : Tendsto (fun i => (Y i).w * (Y i).L / (Y i).γ) l (𝓝 0)) :
    Tendsto (fun i => normalized (Y i) k) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => ((Y i).w * (Y i).L / (Y i).γ) / (2*Real.log 7)) l (𝓝 0) by
      simpa using h.div_const (2 * Real.log 7))
    (show Tendsto (fun i => 200 * ((Y i).w * (Y i).L / (Y i).γ)) l (𝓝 0) by
      simpa using h.const_mul 200) ?_ ?_
  · filter_upwards [hm,hL] with i hi hl
    exact (normalized_bounds k hi hl).1
  · filter_upwards [hm,hL] with i hi hl
    exact (normalized_bounds k hi hl).2

include hm hL in
theorem unbounded (k : Kind)
    (h : Tendsto (fun i => (Y i).w * (Y i).L / (Y i).γ) l atTop) :
    Tendsto (fun i => normalized (Y i) k) l atTop := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<7)
  apply tendsto_atTop_mono' _ _ (h.atTop_div_const (by positivity : (0:ℝ)<2*Real.log 7))
  filter_upwards [hm,hL] with i hi hl
  exact (normalized_bounds k hi hl).1

end Price

end
end PaperMath.Bridge
