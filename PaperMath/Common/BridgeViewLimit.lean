module

public import PaperMath.Common.BridgeViewTangent

/-! B.50–B.51 at an unbounded stopping time. Take the supremum in the affine inequality and optimize afterwards. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable {pa pb a e n : ℝ}

/-- A pending run can later submit correctly. We therefore take the
supremum of finite success probabilities before using the final error. -/
theorem pass_horizon (ha : 1/16 ≤ pa) (hb : 1/1024 ≤ pb)
    (S : ℕ → ℝ) (hs : 1 - e ≤ ⨆ k, S k)
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ k, (1+t) * (pa - 1 + S k - a) ≤
      pa * Real.exp t / pb * (1 - S k) + Real.log 7 * n) (t : ℝ) (ht : 0 ≤ t) :
    (1+t) * (pa - a - e) ≤ pa * Real.exp t / pb * e + Real.log 7 * n := by
  have hpa : 0 < pa := by linarith
  have hpb : 0 < pb := by linarith
  let d := pa * Real.exp t / pb
  have hd : 0 < 1 + t + d := by unfold d; positivity
  have h : 1 - e ≤ (d + Real.log 7 * n - (1+t) * (pa-1-a)) / (1+t+d) := by
    apply hs.trans
    apply ciSup_le
    intro k
    rw [le_div_iff₀ hd]
    unfold d
    linarith only [hf t ht k]
  rw [le_div_iff₀ hd] at h
  unfold d at h
  linarith only [h]

theorem optimize (ha : 1/16 ≤ pa) (hb : 1/1024 ≤ pb)
    (hs : a + e ≤ (1/1024)/2) (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (hn : 0 ≤ n)
    (h : ∀ t : ℝ, 0 ≤ t → (1+t) * (pa - a - e) ≤
      pa * Real.exp t / pb * e + Real.log 7 * n) :
    0 < e ∧ Real.log ((1/1024) / (2 * e)) / (32 * Real.log 7) ≤ n := by
  have hpa : 0 < pa := by linarith
  have hpb : 0 < pb := by linarith
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have hr : 1/32 ≤ pa - a - e := by linarith
  have he : 0 < e := by
    by_contra! h0
    have heq : e = 0 := by linarith
    have hx := h (32 * Real.log 7 * n + 1) (by positivity)
    rw [heq,mul_zero] at hx
    rw [heq] at hr
    linarith only [hx,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 1 + (32 * Real.log 7 * n + 1) by positivity)]
  let t := Real.log ((1/1024) / (2 * e))
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hu : pa * Real.exp t / pb * e ≤ pa / 2 := by
    unfold t
    rw [Real.exp_log (by positivity : (0:ℝ) < (1/1024) / (2 * e))]
    field_simp
    linarith only [hb]
  refine ⟨he,(div_le_iff₀ (by positivity)).mpr ?_⟩
  change t ≤ _
  linarith only [h t ht, hu, mul_le_mul_of_nonneg_left hr ht,
    show pa/2 ≤ pa - a - e by linarith]

end ViewTest

end
end PaperMath.Bridge
