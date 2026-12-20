module

public import PaperMath.Common.RelativeCell
public import PaperMath.Common.RelativeChain
public import PaperMath.Common.RelativeGap

/-! The exact F.3 execution. Choose the displayed weights, even if the cell admits a lower-mass certificate. Apply the fee and risk inequalities to this very execution. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH Fees FixedLesson LinearStageExecution
variable {m r : ℕ}

theorem uniform_unit (n : ℕ) : 0 ≤ (1:ℝ)/distance n ∧ (1:ℝ)/distance n ≤ 1 := by
  have h : (1:ℝ) ≤ distance n := by exact_mod_cast (show 1 ≤ distance n by unfold distance; omega)
  exact ⟨by positivity,div_le_self zero_le_one h⟩

theorem weights_unit (j : Fin (m+1)) (k : Block (r+1) j) :
    0 ≤ weights (r := r) j k ∧ weights (r := r) j k ≤ 1 := by
  rw [weights]
  split_ifs
  · change 0 ≤ firstWeights r (coord _ j k) ∧ firstWeights r (coord _ j k) ≤ 1
    generalize coord _ j k = i
    cases i using Fin.cases with
    | zero => simp [firstWeights]
    | succ i => simpa only [firstWeights,Fin.cons_succ] using uniform_unit r
  · exact uniform_unit _

def stageMass (r : ℕ) (j : Fin (m+1)) :=
  certificateMass (weights (r := r) j)

variable (m : ℕ) (hr : 16 ≤ r+1) (C : Code r) (B : Code (r+1))

def explicitPlan :
    Chain (A m r) (time m r) (job m hr).δ (V C B m) (stageMass r) := by
  let W := job m hr
  have hR : 1 ≤ Fintype.card (World m r) := le_trans (by decide : 1 ≤ 16) W.large
  have hb := D2.block_count_bounds W.stage W.nonempty hR
  let D (j : Fin (m+1)) (label : Idx C B j → ZMod 2) (y : World m r → ZMod 2) :=
    cellTest ((lesson C B m).cell j label y) (fun i => W.p i.val) (fun i => W.noise i.val)
      W.large hb.1 hb.2 (W.nonempty j) (Fintype.card_subtype_le _) W.δpos (access m hr).1
      (weights (r := r) j) (fun _ hz => affine_weights C B j label y hz) (weights_unit j)
  exact ⟨lesson C B m,fun j l y => (D j l y).val, fun j l y => (D j l y).property⟩

theorem same_lesson : (explicitPlan m hr C B).lesson = lesson C B m := rfl

section
attribute [local instance] stateDec
variable {ι ρ : Type*} [Fintype ι] {n : ℕ}
    {M : Matrix ρ ι (ZMod 2)} {s : ι → Fin n} {δ : ℝ}
    {U : Spaces s} {t : Fin n → ℝ} (P : Chain M s δ U t) (x : ι → ZMod 2)

def miss := FiniteStageChain.expect (P.tapeLaw (P.encode (M.mulVec x)) x)
  (fun w => if P.failure (P.encode (M.mulVec x)) x w then 1 else 0)

def average := FiniteStageChain.expect (P.tapeLaw (P.encode (M.mulVec x)) x)
  (fun w => (P.paidCalls (P.encode (M.mulVec x)) x w:ℝ))

def capBound : Prop := ∀ w, (P.paidCalls (P.encode (M.mulVec x)) x w:ℝ) ≤
  Fintype.card ι * C2.observationRate (Fintype.card ι) (Real.log (1/δ))

theorem miss_le (hn : 1 ≤ n) : miss P x ≤ δ := P.risk hn x

theorem average_le (hR : 16 ≤ Fintype.card ι) (hl : 0 ≤ Real.log (1/δ)) :
    capBound P x ∧ average P x ≤ (2^34:ℝ) * (Real.log (1/δ) * (∑ j, t j) +
      RankSums.P (stageWidth s) + Real.log (1/δ)/(Fintype.card ι:ℝ)^2) :=
  ⟨P.path hR hl _ x,(P.expected_calls x).trans_eq
    (quota_sum _ _ _ (le_trans (by decide : 1 ≤ 16) hR))⟩
end

def expense (x : World m r → ZMod 2) :=
  size (V C B m) + (job m hr).w * average (explicitPlan m hr C B) x

theorem explicit_risk (x : World m r → ZMod 2) :
    miss (explicitPlan m hr C B) x ≤ (job m hr).δ :=
  miss_le _ x (Nat.succ_pos _)

theorem explicit_count (x : World m r → ZMod 2) :
    let W := job m hr
    let P := explicitPlan m hr C B
    capBound P x ∧ average P x ≤
      (2^34:ℝ) * (W.L * total m r + W.proposal + W.L/(Fintype.card (World m r):ℝ)^2) := by
  let W := job m hr
  have hL : 0 ≤ W.L :=
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (access m hr).1
  have h := average_le (explicitPlan m hr C B) x W.large hL
  have ht : (∑ j : Fin (m+1), stageMass r j) = total m r := total_eq m r
  rw [ht] at h
  exact h

theorem explicit_fee (x : World m r → ZMod 2) :
    let W := job m hr
    expense m hr C B x ≤ 2 * constant * W.uSum ∧
    1/(4 * constant) * separation (r+1) * expense m hr C B x ≤ literalFee m hr := by
  let W := job m hr
  suffices h : expense m hr C B x ≤ 2 * constant * W.uSum from
    ⟨h,literal_comparison m hr h⟩
  have hc := add_le_add (le_refl (size (V C B m)))
    (mul_le_mul_of_nonneg_left (explicit_count m hr C B x).2 W.wpos.le)
  apply hc.trans
  have hu := W.one_le_uSum
  have ha : 1 ≤ 2 * W.uSum := by linarith
  have ht : 0 ≤ total m r := by unfold total; positivity
  have hN : size (V C B m) + total m r ≤ 4 * (2 * W.uSum) :=
    (aggregate C B m hr).trans (by linarith)
  have hf := absorb (le_trans (by decide : 1 ≤ 16) W.large) W.wpos.le W.γpos.le
    (matched_job m hr).2 ha (size_nonneg (V C B m)) ht hN (access m hr).2.2
  change (1:ℝ) * size (V C B m) + W.w * ((2^34:ℝ) *
    (W.L * total m r + W.proposal + W.L/(Fintype.card (World m r):ℝ)^2)) ≤
      constant * 1 * (2 * W.uSum) at hf
  rw [one_mul,mul_one] at hf
  exact hf.trans_eq (by ring)

end
end PaperMath.Relative
