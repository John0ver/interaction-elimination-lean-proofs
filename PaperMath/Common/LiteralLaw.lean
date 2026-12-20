module

public import PaperMath.Common.LiteralSubmission
public import PaperMath.Common.CalibrationWorkflow

/-! Risk and pathwise fees for the literal-transmission baseline.
The common sample includes unused future observations. Only reached
blocks are paid for, including a failed block itself. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal.Literal
noncomputable section
open BSC Fees
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ)
  (P : Mask m r (h r)) (x : Pos m r → ZMod 2)

local instance missingEq : DecidableEq (Missing m r) := Classical.decEq _

abbrev n := BoundedBlock.samples (Fintype.card (Pos m r)) (work B P).δ
abbrev Tape := Missing m r → Fin (n B P) → Bool

def law : Tape B P → ℝ :=
  wordObservationLaw ((work B P).p ∘ loc) (x ∘ loc) (n B P)

def bill (z : Tape B P) : ℝ :=
  γ * ((m:ℝ)*h r) + (work B P).w * calls P (n B P) x (binaryMajorityWord z)

theorem prob :
    (∀ z, 0 ≤ law B P x z) ∧ ∑ z, law B P x z = 1 :=
  ⟨wordObservationLaw_nonneg ((work B P).p ∘ loc) (fun _ => by change (0:ℝ) ≤ 1/4; norm_num)
    (fun _ => by change (1:ℝ)/4 ≤ 1; norm_num) (x ∘ loc) (n B P),
    wordObservationLaw_sum ((work B P).p ∘ loc) (x ∘ loc) (n B P)⟩

theorem samples :
    Real.exp (-(n B P:ℝ)/32) ≤ (work B P).δ / Fintype.card (Pos m r) ∧
    (n B P:ℝ) ≤ 200 * (work B P).L := by
  let W := work B P
  have hR := W.large
  have hv := vote_bounds hR (show 1 ≤ Fintype.card (Pos m r) by omega) le_rfl
    W.δpos (log_job B (Q r) P (even (Q r) P))
  exact ⟨hv.1,hv.2.1⟩

theorem risk :
    (∑ z, law B P x z * if ∃ i, ¬ correct P x (binaryMajorityWord z) i then 1 else 0) ≤
      (work B P).δ := by
  have he := wordObservationLaw_error ((work B P).p ∘ loc)
    (fun _ => by change (0:ℝ) ≤ 1/4; norm_num)
    (fun _ => by change (1:ℝ)/4 ≤ 3/8; norm_num)
    (n B P) (BoundedBlock.samples_pos _ _) (x ∘ loc)
  have hr : (0:ℝ) < Fintype.card (Pos m r) := by
    rw [card]
    positivity
  apply le_trans _ (he.trans ((mul_le_mul
    (Nat.cast_le.mpr (Fintype.card_le_of_injective loc loc_injective))
    (samples B P).1 (Real.exp_pos _).le (Nat.cast_nonneg _)).trans
    (le_of_eq (mul_div_cancel₀ _ hr.ne'))))
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ ((prob B P x).1 _)
  by_cases hz : binaryMajorityWord z = x ∘ loc
  · simp [hz,succeeds]
  · simp only [hz,ne_eq,not_false_eq_true,↓reduceIte]
    split_ifs <;> norm_num

theorem per_path (hr : 64 ≤ r) (z : Tape B P) :
    γ * ((m:ℝ)*h r) ≤ bill B P x z ∧
    bill B P x z ≤ γ * ((m:ℝ)*h r) + 400 * γ * target m r := by
  let W := work B P
  refine ⟨le_add_of_nonneg_right (mul_nonneg W.wpos.le (Nat.cast_nonneg _)),?_⟩
  apply add_le_add le_rfl
  have hc : (calls P (n B P) x (binaryMajorityWord z):ℝ) ≤ target m r * n B P := by
    have h := cap P (n B P) x (binaryMajorityWord z)
    rw [count hr] at h
    unfold target
    exact_mod_cast h
  have ht : 0 ≤ target m r := zero_le_one.trans (target_pos m r)
  have hw : W.w * W.L ≤ 2 * γ := (matched B P).2
  apply (mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left (samples B P).2 ht)) W.wpos.le).trans
  change W.w * (target m r * (200 * W.L)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hw ht]

end
end PaperMath.Calibration.Reveal.Literal
