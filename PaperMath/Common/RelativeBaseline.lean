module

public import PaperMath.Common.RelativePrices
public import PaperMath.Common.BitObservationLaw
public import PaperMath.Common.OddMajority
public import PaperMath.Common.WordObservationLaw

/-! Literal relative-record baseline in F.3. Only the first-block anchor is observed, with an odd majority. All complete submissions are determined by the transmitted records and this vote. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH BSC BoundedBlock
variable {m r : ℕ}

variable {ι : Type} [Fintype ι]

def recover (a : ι) (v : Other a → ZMod 2) (b : ZMod 2) (i : ι) : ZMod 2 :=
  if h : i = a then b else v ⟨i,h⟩ + b

theorem recover_exact (a : ι) (x : ι → ZMod 2) (b : ZMod 2) :
    recover a ((star a).mulVec x) b = x ↔ b = x a := by
  constructor
  · intro h
    simpa [recover] using congrFun h a
  · rintro rfl
    funext i
    by_cases hi : i = a
    · simp [hi,recover]
    · simp [recover,hi,record,add_assoc,CharTwo.add_self_eq_zero]

theorem record_count [DecidableEq ι] (a : ι) :
    Fintype.card (Other a) = Fintype.card ι - 1 := by
  unfold Other
  change Fintype.card {i : ι // ¬ i = a} = _
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

def baseline (a : ι) (v : Other a → ZMod 2) {n : ℕ} (z : Fin n → Bool) : ι → ZMod 2 :=
  recover a v (boolBitEquiv (majorityBit z))

theorem baseline_error (a : ι) (x : ι → ZMod 2) (n : ℕ) (hn : 0 < n) :
    (∑ z, bitObservationLaw (1/4) (boolBitEquiv.symm (x a)) n z *
      if baseline a ((star a).mulVec x) z ≠ x then 1 else 0) ≤ Real.exp (-(n:ℝ)/32) := by
  simp only [baseline,ne_eq,recover_exact,← Equiv.eq_symm_apply]
  exact bitObservationLaw_majority_error (by norm_num) (by norm_num) _ _ hn

variable (m : ℕ) (hr : 16 ≤ r+1)

def repeats := repetitions (1/(job m hr).δ)

theorem first_sensor : time m r (anchor m r) = 0 := rfl

theorem ratio_two : 2 ≤ 1/(job m hr).δ := by
  rw [le_div_iff₀ (job m hr).δpos]
  have h : (job m hr).δ ≤ 1/8 := small_risk (Nat.succ_pos _) (Nat.succ_pos _)
  linarith

theorem anchor_only (x : World m r → ZMod 2) :
    let n := repeats m hr
    let a := anchor m r
    0 < n ∧ Odd n ∧ (n:ℝ) ≤ 100 * (job m hr).L ∧
    (∑ z, bitObservationLaw (1/4) (boolBitEquiv.symm (x a)) n z *
      if baseline a ((A m r).mulVec x) z ≠ x then 1 else 0) ≤ (job m hr).δ := by
  have h := ratio_two m hr
  refine ⟨repetitions_pos _,repetitions_odd _,repetitions_le h,?_⟩
  exact ((baseline_error _ x _ (repetitions_pos _)).trans
    (repetitions_error (le_trans (by norm_num : (1:ℝ) ≤ 2) h))).trans_eq (one_div_one_div _)

def literalFee : ℝ := Fintype.card (Other (anchor m r)) + (job m hr).w * repeats m hr

theorem literal_bounds :
    let R := (Fintype.card (World m r):ℝ)
    R / 2 ≤ R - 1 ∧ R - 1 ≤ literalFee m hr ∧
    literalFee m hr ≤ R - 1 + 100 * Real.log 2 ∧ literalFee m hr ≤ 8 * R := by
  let W := job m hr
  have hR : (16:ℝ) ≤ Fintype.card (World m r) := by exact_mod_cast W.large
  have hu : W.w * repeats m hr ≤ 100 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left (repetitions_le (ratio_two m hr)) W.wpos.le
    have he : W.w * W.L = Real.log 2 := price_eq (Nat.succ_pos _) (Nat.succ_pos _)
    change W.w * repeats m hr ≤ W.w * (100 * W.L) at h
    linarith only [h,he]
  have hn : 0 ≤ W.w * repeats m hr := mul_nonneg W.wpos.le (Nat.cast_nonneg _)
  have h1 : 1 ≤ Fintype.card (World m r) := le_trans (by decide : 1 ≤ 16) W.large
  dsimp only
  rw [literalFee,record_count (anchor m r),Nat.cast_sub h1,Nat.cast_one]
  exact ⟨by linarith,le_add_of_nonneg_right hn,add_le_add le_rfl hu,
    by linarith only [hu,hR,Real.log_two_lt_d9]⟩

end
end PaperMath.Relative
