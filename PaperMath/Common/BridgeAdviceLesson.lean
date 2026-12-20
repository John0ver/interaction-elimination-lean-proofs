module

public import PaperMath.Common.BridgeNoLesson
public import PaperMath.Appendix.MRemarks

/-! M.2. The parity bit and the reliable continuation belong to a single protocol on the original tapes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol BoundedBlock MExamples 


namespace Advice
variable {ι : Type*} [Fintype ι] {m : ℕ}

def message (v : ZMod 2) : Bool := decide (v = 1)

theorem message_value : ∀ b, message (bitValue b) = b := by decide

theorem value_message : ∀ v, bitValue (message v) = v := by decide

variable (W : Workflow ι Unit m)

/-- Send the expert's single linear record, then ignore it. -/
def lesson (n : ℕ) : Teaching W Bool where
  width := 1
  encode t := message (t ())
  write t := [t]
  parse v := v.headD false
  size _ := rfl
  recover _ := rfl
  plan _ := (Majority.lesson W n).plan ()

def linear (n : ℕ) : (lesson W n).policy.Linear where
  index := Unit
  S := W.M
  legal := le_rfl
  only _ _ h := congrArg (lesson W n).policy.encode h
  read b _ := bitValue b
  values x := by
    funext u
    cases u
    exact value_message _

abbrev repeats := samples (Fintype.card ι) W.δ
abbrev policy := (lesson W (repeats W)).policy

theorem feasible (hd : W.δ ≤ 1/8) : (policy W).Safe ∧
    (policy W).fees ∈ (classes W).linear ∧
    ∀ x b, (policy W).fees x b ≤ W.γ + W.w * (Fintype.card ι * (repeats W:ℝ)) := by
  obtain ⟨h1,h2,_⟩ := appendix_H21 W.large W.δpos hd
  have hh : (Fintype.card ι:ℝ) * Real.exp (-(repeats W:ℝ)/32) ≤ W.δ :=
    (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by have := W.large; positivity))
  have h := (lesson W (repeats W)).performance (ε := fun j =>
      (stageWidth W.stage j:ℝ) * Real.exp (-(repeats W:ℝ)/32))
    (c := fun j => (stageWidth W.stage j : ℝ) * repeats W)
    (fun j => by positivity) (fun j => by positivity)
    (by rwa [← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum])
    (Majority.blocks W _ (samples_pos _ _))
  refine ⟨h.1,Strategy.linear_mem _ h.1 (linear W _),fun x b => ?_⟩
  simpa only [show (lesson W (repeats W)).width = 1 from rfl,Nat.cast_one,mul_one,
    ← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum] using h.2 x b

end Advice

end
end PaperMath.Bridge
