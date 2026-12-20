module

public import PaperMath.Common.CorrectionNumbers
public import PaperMath.Appendix.E1

/-! J.38–J.39. All risk levels up to 1/8, for a single block.
Comparison is first obtained on the common stopped prefix and then
transferred to the actual counts of the same observation ledger. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open scoped Classical

theorem confidence_eighth {δ q : ℝ} (hd : 0 < δ) (he : δ ≤ 1/8)
    (hq : 1-δ ≤ q) :
    Real.log (1/δ)/2 ≤ 7/8 * (Real.log (1/δ) - Real.log (8/7)) ∧
    7/8 * (Real.log (1/δ) - Real.log (8/7)) ≤ q * Real.log (q/δ) := by
  have hL := Acquisition.log_eight hd he
  have hq' : 7/8 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hs := Real.log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ)/7)
  have hl := Real.log_le_log (by norm_num) hq'
  rw [show (7:ℝ)/8 = (8/7 : ℝ)⁻¹ by norm_num,Real.log_inv] at hl
  have h : Real.log (1/δ) - Real.log (8/7) ≤ Real.log (q/δ) := by
    rw [one_div,Real.log_inv,Real.log_div hq0.ne' hd.ne']
    linarith
  exact ⟨by linarith,mul_le_mul hq' h (by linarith) hq0.le⟩

namespace Experiment.Ledger
variable {ι ρ κ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
    {X : Experiment ι ρ A E 1} (C : X.Ledger) {w γ K δ : ℝ}

theorem appendix_J38 (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hrisk : X.Reliable δ) (x v : ι → ZMod 2) (hv : S.mulVec v = 0) (hn : v ≠ 0) :
    (∫ z in X.G x 0, (1/7:ℝ) ^ (∑ i ∈ differingCoordinates 0 v,
      C.queries x z i) ∂X.μ) ≤ δ := by
  have hi (i : ι) : (X.stage i).val = (0:Fin 1).val := by omega
  have he : S.mulVec x = S.mulVec (x+v) := by rw [Matrix.mulVec_add,hv,add_zero]
  have hdiff : ∃ i, (X.stage i).val = (0:Fin 1).val ∧ x i ≠ (x+v) i := by
    by_contra! h
    apply hn
    funext i
    exact add_left_cancel ((h i (hi i)).symm.trans (add_zero (x i)).symm)
  have h := X.comparison S hS hrisk x (x+v) 0 0 le_rfl he
    (fun i hlt => (not_lt_of_ge (hi i).ge hlt).elim) hdiff
  let D := differingCoordinates 0 v
  have hD : Finset.univ.filter (fun i => (X.stage i).val = (0:Fin 1).val ∧
      x i ≠ (x+v) i) = D := by
    ext i
    simp [D,differingCoordinates,eq_comm]
  rw [hD] at h
  have hm : Measurable (fun z => ∑ i ∈ D, C.queries x z i) :=
    Finset.measurable_sum D (fun i _ => C.measurable_count x i)
  have hm' : Measurable (fun z => ∑ i ∈ D, X.calls x 0 z i) :=
    Finset.measurable_sum D (fun i _ => X.measurable_calls x 0 i)
  apply le_trans _ h
  apply integral_mono_ae (count_integrable hm) (count_integrable hm')
  have hall := ae_all_iff.mpr (C.prefix_le x 0 le_rfl)
  filter_upwards [ae_restrict_of_ae hall] with z hz
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Finset.sum_le_sum (fun i _ => Nat.cast_le.mp (hz i)))

theorem appendix_J39 (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (x v : ι → ZMod 2) (hv : S.mulVec v = 0) (hn : v ≠ 0) :
    Real.log (1/δ)/2 ≤ X.μ.real (X.G x 0) * Real.log (X.μ.real (X.G x 0)/δ) ∧
    X.μ.real (X.G x 0) * Real.log (X.μ.real (X.G x 0)/δ) ≤
      Real.log 7 * ∑ i ∈ differingCoordinates 0 v, C.meanQueries x i := by
  let D := differingCoordinates 0 v
  have hm : Measurable (fun z => ∑ i ∈ D, C.queries x z i) :=
    Finset.measurable_sum D (fun i _ => C.measurable_count x i)
  have hf : Integrable (fun z => ((∑ i ∈ D, C.queries x z i : ℕ):ℝ)) X.μ := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun i _ => C.queries_integrable hw hg.le hK x i)
  have hq := X.success_mass hrisk x 0 le_rfl
  have ha := confidence_eighth hd he hq
  have hpos : 0 < X.μ.real (X.G x 0) := by linarith
  have h := log_count_lower hm _ hf.integrableOn hpos hd (C.appendix_J38 S hS hrisk x v hv hn)
  refine ⟨ha.1.trans ha.2,h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num)))⟩
  apply le_trans (setIntegral_le_integral hf (Eventually.of_forall fun _ => Nat.cast_nonneg _))
  simp only [Nat.cast_sum,meanQueries]
  exact le_of_eq (integral_finsetSum _ (fun i _ => C.queries_integrable hw hg.le hK x i))

end Experiment.Ledger
end
end PaperMath.Observation
