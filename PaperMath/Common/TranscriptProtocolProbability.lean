module

public import PaperMath.Common.TranscriptProtocol

/-! Finite-prefix failure probabilities for the actual protocol compiler.
Pending truncations carry zero loss. Consequently finite event truncation does
not manufacture failures; abandonment and wrong completed submissions do. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical
namespace QueryTree
variable {ι β : Type*}

/-- Structural prefix agreement compares a bounded success-selection density
with any nonnegative actual loss that charges abandonment and the wrong answer. -/
theorem PrefixRelated.loss_comparison {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (world : ι → Bool)
    (wrong : β) (loss : Option β → ℝ) (hloss : ∀ b, 0 ≤ loss b)
    (hnone : loss none = 1) (hwrong : loss (some wrong) = 1)
    {forced actual : QueryTree ι β} (hrel : PrefixRelated forced actual)
    (f : forced.Record → ℝ) (hf1 : ∀ r, f r ≤ 1)
    (hfsupport : ∀ r, forced.answer r ≠ some wrong → f r = 0) :
    forced.expect p world f ≤ actual.expect p world (fun r => loss (actual.answer r)) := by
  induction hrel with
  | rejected actual =>
    have hz : f = fun _ => 0 := funext (fun r => hfsupport r (by simp [answer]))
    rw [hz, expect_const]
    exact expect_nonneg hp hp' world actual _ (fun r => hloss _)
  | abandoned forced =>
    rw [expect_terminal]
    change forced.expect p world f ≤ loss none
    rw [hnone]
    exact (expect_mono hp hp' world forced hf1).trans_eq (expect_const p world forced 1)
  | submitted b =>
    rw [expect_terminal, expect_terminal]
    change f PUnit.unit ≤ loss (some b)
    by_cases hb : b = wrong
    · subst b; rw [hwrong]; exact hf1 PUnit.unit
    · rw [hfsupport PUnit.unit (by intro h; exact hb (Option.some.inj h))]
      exact hloss _
  | queried i forced actual hrel ih =>
    rw [expect_query, expect_query]
    apply Finset.sum_le_sum
    intro b hb
    apply mul_le_mul_of_nonneg_left _ (responseMass_nonneg (hp i) (hp' i) _ _)
    exact ih b (fun r => f ⟨b, r⟩) (fun r => hf1 ⟨b, r⟩) (fun r hr => hfsupport ⟨b, r⟩ hr)

end QueryTree

section TapeMixture
variable {ι β T A E : Type*} [Fintype A] [Fintype E]

def actualLossProbability (agentMass : A → ℝ) (expertMass : E → ℝ) (p : ι → ℝ)
    (world : ι → Bool) (loss : Option β → ℝ) (actual : E → A → QueryTree ι β) : ℝ :=
  ∑ r : ActualRecord actual, actualRecordMass agentMass expertMass p world actual r *
    loss ((actual r.2.1 r.1).answer r.2.2)

theorem actualLossProbability_eq (agentMass : A → ℝ) (expertMass : E → ℝ) (p : ι → ℝ)
    (world : ι → Bool) (loss : Option β → ℝ) (actual : E → A → QueryTree ι β) :
    actualLossProbability agentMass expertMass p world loss actual =
      ∑ a, agentMass a * ∑ e, expertMass e *
        (actual e a).expect p world (fun r => loss ((actual e a).answer r)) := by
  simp only [actualLossProbability, actualRecordMass, Fintype.sum_sigma,
    QueryTree.expect, Finset.mul_sum, mul_assoc]

omit [Fintype A] in
theorem expert_pruning_loss {expertMass : E → ℝ} {p : ι → ℝ}
    (he : ∀ e, 0 ≤ expertMass e) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (compatible : T → E → Bool) (t : T)
    (wrong : β) (loss : Option β → ℝ) (hloss : ∀ b, 0 ≤ loss b)
    (hnone : loss none = 1) (hwrong : loss (some wrong) = 1)
    (forced : QueryTree ι β) (actual : E → QueryTree ι β)
    (hrel : ∀ e, compatible t e = true → QueryTree.PrefixRelated forced (actual e))
    (f : forced.Record → ℝ) (hf1 : ∀ r, f r ≤ 1)
    (hfsupport : ∀ r, forced.answer r ≠ some wrong → f r = 0) :
    FiniteScript.alpha expertMass compatible t * forced.expect p world f ≤
      ∑ e, expertMass e * (actual e).expect p world (fun r => loss ((actual e).answer r)) := by
  rw [FiniteScript.alpha, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he'
  cases hc : compatible t e
  · simp only [Bool.false_eq_true, ite_false, mul_zero, zero_mul]
    exact mul_nonneg (he e) (QueryTree.expect_nonneg hp hp' world (actual e) _ (fun r => hloss _))
  · simp only [ite_true, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((hrel e hc).loss_comparison hp hp' world wrong loss hloss hnone hwrong f hf1 hfsupport) (he e)

theorem independent_tapes_loss_comparison {agentMass : A → ℝ} {expertMass : E → ℝ} {p : ι → ℝ}
    (ha : ∀ a, 0 ≤ agentMass a) (he : ∀ e, 0 ≤ expertMass e)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (compatible : T → E → Bool) (t : T)
    (wrong : β) (loss : Option β → ℝ) (hloss : ∀ b, 0 ≤ loss b)
    (hnone : loss none = 1) (hwrong : loss (some wrong) = 1)
    (forced : A → QueryTree ι β) (actual : E → A → QueryTree ι β)
    (hrel : ∀ e a, compatible t e = true → QueryTree.PrefixRelated (forced a) (actual e a))
    (f : AgentRecord forced → ℝ) (hf1 : ∀ r, f r ≤ 1)
    (hfsupport : ∀ r, (forced r.1).answer r.2 ≠ some wrong → f r = 0) :
    FiniteScript.alpha expertMass compatible t * (∑ r, f r * retainedMass agentMass p world forced r) ≤
      actualLossProbability agentMass expertMass p world loss actual := by
  rw [retained_density_eq_tape_expect agentMass p world forced wrong f hfsupport,
    actualLossProbability_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha'
  have h := expert_pruning_loss he hp hp' world compatible t wrong loss hloss hnone hwrong
    (forced a) (fun e => actual e a) (fun e h => hrel e a h) (fun r => f ⟨a, r⟩)
    (fun r => hf1 ⟨a, r⟩) (fun r h => hfsupport ⟨a, r⟩ h)
  simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left h (ha a)

end TapeMixture

namespace Protocol
variable {ι β T A E : Type*}

def prefixLoss (truth : β) : Option (PrefixAnswer β) → ℝ
  | none => 1
  | some .pending => 0
  | some (.chosen b) => if b = truth then 0 else 1

theorem prefixLoss_nonneg (truth : β) (b : Option (PrefixAnswer β)) : 0 ≤ prefixLoss truth b := by
  cases b with
  | none => norm_num [prefixLoss]
  | some b =>
    cases b with
    | pending => norm_num [prefixLoss]
    | chosen b => dsimp [prefixLoss]; split_ifs <;> norm_num

theorem prefixLoss_pending (truth : β) : prefixLoss truth (some .pending) = 0 := rfl

theorem prefixLoss_wrong {truth wrong : β} (h : wrong ≠ truth) :
    prefixLoss truth (some (.chosen wrong)) = 1 := by simp [prefixLoss, h]

/-- The probability comparison for the actual compiled protocol. The structural
prefix relation is proved by `forced_actual_related`, not supplied as a premise.
The selection density can retain all future-success correlations. -/
theorem finite_protocol_failure_comparison [Fintype A] [Fintype E]
    (P : Rules ι β T A E) {agentMass : A → ℝ} {expertMass : E → ℝ} {p : ι → ℝ}
    (ha : ∀ a, 0 ≤ agentMass a) (he : ∀ e, 0 ≤ expertMass e)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (t : T) (truth : ℕ → β) (target n : ℕ)
    (H : History β) (script : List (PublicEvent β)) (priv : List (ι × Bool))
    (hv : P.ValidScript truth target H script) (wrong : β) (hwrong : wrong ≠ truth target)
    (f : AgentRecord (fun a => P.forced a n H script priv) → ℝ)
    (hf1 : ∀ r, f r ≤ 1)
    (hfsupport : ∀ r, (P.forced r.1 n H script priv).answer r.2 ≠ some (.chosen wrong) → f r = 0) :
    FiniteScript.alpha expertMass (fun t e => decide (P.Compatible t e H script)) t *
        (∑ r, f r * retainedMass agentMass p world (fun a => P.forced a n H script priv) r) ≤
      actualLossProbability agentMass expertMass p world (prefixLoss (truth target))
        (fun e a => P.actual a t e truth target n H priv) := by
  apply independent_tapes_loss_comparison ha he hp hp' world
    (fun t e => decide (P.Compatible t e H script)) t (PrefixAnswer.chosen wrong)
    (prefixLoss (truth target)) (prefixLoss_nonneg _) rfl (prefixLoss_wrong hwrong)
    (fun a => P.forced a n H script priv) (fun e a => P.actual a t e truth target n H priv) _ f hf1 hfsupport
  intro e a hc
  exact P.forced_actual_related a t e truth target n H script priv hv (of_decide_eq_true hc)

end Protocol
end
end Transcript
end PaperMath
