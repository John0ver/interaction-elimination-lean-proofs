module

public import PaperMath.Common.MissingFees
public import PaperMath.Common.BitObservationLaw
public import PaperMath.Common.OddMajority

/-! O.1. On a bit invisible to the expert record, compare a general reliable stopped experiment with the fixed odd-majority experiment. The lower bound permits infinite mean observation count. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open MeasureTheory Observation BSC BoundedBlock


open scoped ENNReal
variable {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1/8)

include hd he

theorem binary_charge {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
    {m : ℕ} {X : Experiment ι ρ A E m} (C : X.Ledger)
    (hr : X.Reliable δ) {s : Finset ι} (hs : ReadsOnly X.M s)
    (x : ι → ZMod 2) {i : ι} (hi : i ∉ s) :
    ENNReal.ofReal (7 * Real.log (1/δ) / (16 * Real.log 7)) ≤
      ∫⁻ z, (C.queries x z i : ℝ≥0∞) ∂X.μ :=
  (ENNReal.ofReal_le_ofReal (perMissing_le hd he)).trans
    (C.missing_extended hs hd (by linarith) hr x hi)

theorem binary_upper {p : ℝ} (hp : 1/8 ≤ p ∧ p ≤ 3/8) :
    let n := repetitions (1/δ)
    0 < n ∧ Odd n ∧ (n:ℝ) ≤ 100 * Real.log (1/δ) ∧
    ∀ b : Bool, (∑ w, bitObservationLaw p b n w *
      if majorityBit w ≠ b then 1 else 0) ≤ δ := by
  have h : 2 ≤ 1/δ := (le_div_iff₀ hd).mpr (by linarith)
  refine ⟨repetitions_pos _,repetitions_odd _,repetitions_le h,?_⟩
  intro b
  exact ((bitObservationLaw_majority_error (by linarith [hp.1]) hp.2 b _
    (repetitions_pos _)).trans (repetitions_error (by linarith : 1 ≤ 1/δ))).trans_eq
      (one_div_one_div _)

omit hd he in
theorem residual_split {Φ T L : ℝ} (h : Φ ≤ L + 2*T) :
    Φ/4 ≤ T ∨ Φ/2 < L := by
  by_cases ht : Φ/4 ≤ T
  · exact Or.inl ht
  · exact Or.inr (by linarith)

end
end PaperMath.Design
