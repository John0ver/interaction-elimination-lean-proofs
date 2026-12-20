module

public import PaperMath.Common.BridgeJDispatch
public import PaperMath.Common.BridgeNoLesson

/-! J.45–J.46. A threshold depending only on ε, and the explicit uninformative label with the claimed observation and fee bounds. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation RankLesson BoundedBlock
variable {R t h : ℕ} {ρ : Type*}

namespace Full

def rankThreshold (ε : ℝ) := max 16 ⌈Real.exp (Real.log 64/(ε/2))⌉₊

theorem rank_threshold {ε : ℝ} (hε : 0 < ε) (hr : rankThreshold ε ≤ R) :
    Large ε R := by
  obtain ⟨hr₀,hr₁⟩ := max_le_iff.mp hr
  refine ⟨hr₀,?_⟩
  have h := Real.log_le_log (Real.exp_pos _) (Nat.ceil_le.mp hr₁)
  rw [Real.log_exp] at h
  exact (div_le_iff₀' (by positivity)).mp h

variable (W : Workflow (Fin R) ρ 1)

theorem constant_witness (hd : W.δ = 1/8) (hp : W.Matched) :
    let n := 32 * ⌈Real.logb 2 (8*(R:ℝ))⌉₊ + 1
    let P := (Majority.lesson W n).policy
    P.width = 0 ∧ (∀ b x z, (P.C b).paid x z = 0) ∧ P.Safe ∧
    P.Capped ((R:ℝ) * n) ∧ P.fees ∈ (Limited.family W ((R:ℝ)*n)).linear ∧
    (R:ℝ) * n ≤ 128 * R * Real.log R ∧ worst P.fees ≤ 128 * W.γ * R * Real.log R := by
  intro n P
  have hr : 16 ≤ R := by simpa using W.large
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have hR : (0:ℝ) < R := by linarith
  have hδ : (R:ℝ)/W.δ = 8*R := by rw [hd]; ring
  have hs : samples (Fintype.card (Fin R)) W.δ = n := by
    rw [samples,exponent,Fintype.card_fin,hδ]
  obtain ⟨ha,hb,_,_,_,hc⟩ := appendix_H21 W.large W.δpos hd.le
  have he : (Fintype.card (Fin R):ℝ) * Real.exp (-(n:ℝ)/32) ≤ W.δ := by
    rw [← hs]
    exact (mul_le_mul_of_nonneg_left (ha.trans hb) (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by have := W.large; positivity))
  obtain ⟨hP,hf⟩ := Majority.feasible W n (by rw [← hs]; exact samples_pos _ _) he
  have hh := Majority.cap W n
  rw [Fintype.card_fin] at hh
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 8*R)
    (show 8*(R:ℝ) ≤ (R:ℝ)^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  rw [hs,Fintype.card_fin,hδ] at hc
  have hn : (R:ℝ)*n ≤ 128*R*Real.log R := by
    linarith only [mul_le_mul_of_nonneg_left hc hR.le,mul_le_mul_of_nonneg_left hl hR.le]
  refine ⟨rfl,fun _ _ _ => rfl,hP,hh,Limited.linear _ hP (Majority.empty W n) hh,hn,?_⟩
  apply (worst_le _).mpr
  intro x b
  have h := hf x b
  rw [Fintype.card_fin] at h
  have hw := (fixed_prices W.wpos (by rw [Workflow.L,hd]) hp).2
  apply h.trans
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (R:ℝ)*n)).trans
  linarith only [mul_le_mul_of_nonneg_left hn W.γpos.le]

theorem appendix_J45_threshold [Finite ρ] {ε : ℝ}
    (hε : 0 < ε) (he' : ε < 1) (hr : rankThreshold ε ≤ R)
    (hh : (W.M.rank:ℝ) ≤ (R:ℝ)^(1-ε)) (hd : W.δ = 1/8) (hp : W.Matched) :
    let S := classes W
    let T := Limited.family W (128*R*Real.log R)
    ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ S.ad ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ T.lin ∧
    T.lin ≤ 128 * W.γ * R * Real.log R := by
  intro S T
  obtain ⟨ha,hb,hc,_⟩ := Bridge.appendix_J45 he' (rank_threshold hε hr) hh hd hp
  obtain ⟨_,_,_,_,hf,hn,hu⟩ := constant_witness W hd hp
  have hi := (Limited.forget W (128*R*Real.log R)).2.2
  have hg := (Limited.mono W hn).2 hf
  have hlo : ∀ f ∈ S.linear, 0 ≤ worst f := fun f h =>
    worst_nonnegative W f (S.initial_ongoing (S.linear_initial h))
  exact ⟨ha,hb,hc,inclusion hlo ⟨_,hg⟩ hi,(Fees.upper (fun f h => hlo f (hi h)) hg).trans hu⟩

end Full

end
end PaperMath.Bridge
