module

public import PaperMath.Common.OddMajority
public import PaperMath.Common.CappedLinearPlan

/-! One-bit calibration by the prescribed odd number of fresh
observations, at the same per-stage risk as all later checks. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open BoundedBlock BSC
open scoped Classical
variable {R k : ℕ} {δ : ℝ}

theorem vote_bounds (hR : 16 ≤ R) (hk : 1 ≤ k) (hkR : k ≤ R)
    (hd : 0 < δ) (hl : Real.log ((R:ℝ)+1) ≤ Real.log (1/δ)) :
    let L := Real.log (1/δ)
    let n := samples k δ
    Real.exp (-(n:ℝ)/32) ≤ δ/k ∧ (n:ℝ) ≤ 200 * L ∧
    (n:ℝ) ≤ C2.observationRate R L ∧
    (n:ℝ) ≤ FiniteCellExecution.callBound 1 R 1 L := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast hR
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have ht : (k:ℝ) ≤ R := by exact_mod_cast hkR
  have hl' := (Real.log_le_log_iff (by positivity : 0 < (R:ℝ)+1) (by positivity)).mp hl
  have ha : 2 ≤ (k:ℝ)/δ := by rw [← mul_one_div]; nlinarith
  have h0 := (Real.log_nonneg (by simp : (1:ℝ) ≤ R+1)).trans hl
  have hs : (samples k δ:ℝ) ≤ 200 * Real.log (1/δ) := by
    have h := (Real.log_le_log hk0 (by linarith : (k:ℝ) ≤ (R:ℝ)+1)).trans hl
    apply (repetitions_le ha).trans
    rw [Real.log_div hk0.ne' hd.ne']
    rw [one_div,Real.log_inv] at h ⊢
    linarith
  refine ⟨?_,hs,hs.trans ?_,hs.trans ?_⟩
  · exact (repetitions_error (show 1 ≤ (k:ℝ)/δ by linarith)).trans_eq (by field_simp)
  · have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans (C2.log_large hR)))
      (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1024) h0) (C2.verificationRate_nonneg R h0))
    unfold C2.observationRate
    linarith only [h0,hp]
  · have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1 + 1)
    have hn := div_nonneg h0 (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 3)
    simp only [FiniteCellExecution.callBound,Nat.cast_one,one_mul]
    exact mul_le_mul (by norm_num)
      ((le_add_of_nonneg_right hh).trans (le_add_of_nonneg_right hn)) h0 (by norm_num)

theorem vote {ι : Type*} [Fintype ι] (hc : Fintype.card ι = 1) (D : Set (ι → ZMod 2))
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (hR : 16 ≤ R) (hk : 1 ≤ k) (hkR : k ≤ R)
    (hd : 0 < δ) (hl : Real.log ((R:ℝ)+1) ≤ Real.log (1/δ)) :
    ∃ V : FiniteCellExecution D (δ/k)
        (FiniteCellExecution.callBound 1 R 1 (Real.log (1/δ))),
      (∀ z, V.calls z = samples k δ) ∧
      ∀ z, (V.calls z:ℝ) ≤ C2.observationRate R (Real.log (1/δ)) := by
  let n := samples k δ
  obtain ⟨he,_,hc',hb⟩ := vote_bounds hR hk hkR hd hl
  have h0 (i) : 0 ≤ p i := by linarith [(hp i).1]
  refine ⟨{ Sample := ι → Fin n → Bool
            sampleFintype := inferInstance
            law := fun x => wordObservationLaw p x n
            output := binaryMajorityWord
            calls := fun _ => n
            cap := n
            law_nonneg := fun x => wordObservationLaw_nonneg p h0
              (fun i => by linarith [(hp i).2]) x n
            law_sum := fun x => wordObservationLaw_sum p x n
            calls_cap := fun _ => le_rfl
            risk := ?_
            expected_calls := ?_ },fun _ => rfl,fun _ => hc'⟩
  · intro x _
    have h := wordObservationLaw_error p h0 (fun i => (hp i).2) n (samples_pos _ _) x
    rw [hc,Nat.cast_one,one_mul] at h
    simpa only [ne_eq,ite_not] using h.trans he
  · intro x _
    rw [← Finset.sum_mul,wordObservationLaw_sum,one_mul]
    exact hb

end
end PaperMath.Calibration
