module

public import PaperMath.Common.ObservationCase

/-! B.9 and E.3. The certificate uses the unconditional first moment of the
number of actual calls on the event of a successful submission. Calls made on
other paths are nonnegative. The charge comparison below also uses the
smaller event of full success. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open MeasureTheory Filter
open Transcript.Protocol
open scoped Classical
variable {ι ρ κ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E]

/-- The exact coordinate indexing of a lifted difference vector, without any
assumption on the future coordinates selected by the lift. -/
theorem sum_lift_difference (stage : ι → Fin m) (j : Fin m) (v : {i // (stage i).val = j.val} → ZMod 2)
    (x y : ι → ZMod 2) (he : ∀ i : {i // (stage i).val = j.val}, y i.val = x i.val + v i)
    (f : ι → ℝ) :
    (∑ i ∈ differingCoordinates 0 v, f i.val) =
      ∑ i ∈ Finset.univ.filter (fun i => (stage i).val = j.val ∧ x i ≠ y i), f i := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    have hn : (0 : ZMod 2) ≠ v i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property,?_⟩
    rw [he i]
    exact fun h => hn (add_left_cancel (show x i.val + 0 = x i.val + v i by simpa using h))
  · intro a _ b _ h
    exact Subtype.ext h
  · intro i hi
    obtain ⟨_,hj,hne⟩ := Finset.mem_filter.mp hi
    refine ⟨⟨i,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro hv
    apply hne
    have h := he ⟨i,hj⟩
    change (0 : ZMod 2) = v ⟨i,hj⟩ at hv
    simpa [← hv] using h.symm
  · intro _ _
    rfl

theorem lift_nonempty (stage : ι → Fin m) (j : Fin m) (v : {i // (stage i).val = j.val} → ZMod 2)
    (hv : v ≠ 0) (x y : ι → ZMod 2)
    (he : ∀ i : {i // (stage i).val = j.val}, y i.val = x i.val + v i) :
    ∃ i, (stage i).val = j.val ∧ x i ≠ y i := by
  by_contra! hn
  apply hv
  funext i
  have h := (he i).symm.trans (hn i.val i.property).symm
  exact add_left_cancel (h.trans (add_zero (x i.val)).symm)

namespace Experiment
variable (X : Experiment ι ρ A E m)

def FiniteCalls (x : ι → ZMod 2) (stop : ℕ) : Prop :=
  ∀ i, Integrable (fun z => (X.calls x stop z i : ℝ)) X.μ

def meanCalls (x : ι → ZMod 2) (stop : ℕ) (i : ι) : ℝ :=
  ∫ z, (X.calls x stop z i : ℝ) ∂X.μ

theorem meanCalls_nonneg (x : ι → ZMod 2) (stop : ℕ) (i : ι) :
    0 ≤ X.meanCalls x stop i :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem sum_count_integrable (x : ι → ZMod 2) (stop : ℕ) (hf : X.FiniteCalls x stop)
    (D : Finset ι) : Integrable (fun z => ((∑ i ∈ D, X.calls x stop z i : ℕ) : ℝ)) X.μ := by
  simp only [Nat.cast_sum]
  exact integrable_finsetSum _ (fun i _ => hf i)

theorem count_integral_le (x : ι → ZMod 2) (stop : ℕ) (hf : X.FiniteCalls x stop)
    (D : Finset ι) :
    (∫ z in X.G x stop, ((∑ i ∈ D, X.calls x stop z i : ℕ) : ℝ) ∂X.μ) ≤
      ∑ i ∈ D, X.meanCalls x stop i := by
  apply le_trans (setIntegral_le_integral (X.sum_count_integrable x stop hf D)
    (Eventually.of_forall fun z => Nat.cast_nonneg _))
  simp only [Nat.cast_sum,meanCalls]
  exact le_of_eq (integral_finsetSum _ (fun i _ => hf i))

theorem count_lower (x : ι → ZMod 2) (stop : ℕ) (hstop : stop ≤ m-1)
    (hf : X.FiniteCalls x stop) (D : Finset ι)
    {δ : ℝ} (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hcmp : (∫ z in X.G x stop, (1/7 : ℝ) ^ (∑ i ∈ D, X.calls x stop z i) ∂X.μ) ≤ δ) :
    Real.log (1/δ) / 2 ≤ X.μ.real (X.G x stop) * Real.log (X.μ.real (X.G x stop) / δ) ∧
    X.μ.real (X.G x stop) * Real.log (X.μ.real (X.G x stop) / δ) ≤
      Real.log 7 * ∑ i ∈ D, X.meanCalls x stop i := by
  have hq := X.success_mass hrisk x stop hstop
  have hpos : 0 < X.μ.real (X.G x stop) := by linarith [small_risk hδ hL]
  have hm : Measurable (fun z => ∑ i ∈ D, X.calls x stop z i) :=
    Finset.measurable_sum D (fun i _ => X.measurable_calls x stop i)
  refine ⟨confidence_log_bound hδ hL hq, ?_⟩
  exact (log_count_lower hm _ (X.sum_count_integrable x stop hf D).integrableOn
    hpos hδ hcmp).trans (mul_le_mul_of_nonneg_left (X.count_integral_le x stop hf D)
      (Real.log_pos (by norm_num : (1:ℝ)<7)).le)

/-- The same weights work against every alternative, although the lift
used to derive the bound may vary with the alternative. -/
theorem kernel_certificate (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    {δ : ℝ} (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) (j : Fin m) (stop : ℕ) (hj : j.val ≤ stop) (hstop : stop ≤ m-1)
    (hf : X.FiniteCalls x stop) :
    IsCertificate 0 (orthogonal (stageKnowledge (rowSpace S) X.stage j.val) :
      Set ({i // (X.stage i).val = j.val} → ZMod 2))
        (fun i => (2 * Real.log 7 / Real.log (1/δ)) * X.meanCalls x stop i.val) := by
  have hLp : 0 < Real.log (1/δ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  refine ⟨fun i => mul_nonneg (by positivity) (X.meanCalls_nonneg x stop i.val),?_⟩
  intro v hv hn
  obtain ⟨y,hlabel,hprev,he⟩ := kernel_alternative S X.stage x j v hv
  have hdiff := lift_nonempty X.stage j v hn x y he
  have hcmp := X.comparison S hS hrisk x y j stop hj hlabel hprev hdiff
  obtain ⟨h1,h2⟩ := X.count_lower x stop hstop hf _ hδ hL hrisk hcmp
  rw [← Finset.mul_sum, sum_lift_difference X.stage j v x y he (X.meanCalls x stop),
    div_mul_eq_mul_div, le_div_iff₀ hLp]
  linarith

theorem total_observation_lower (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    {δ : ℝ} (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) (hf : X.FiniteCalls x (m-1)) :
    Real.log (1/δ) / (2 * Real.log 7) * workflowTker S X.stage ≤
      ∑ i, X.meanCalls x (m-1) i := by
  have hLp : 0 < Real.log (1/δ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hc : workflowTker S X.stage ≤
      (2 * Real.log 7 / Real.log (1/δ)) * ∑ i, X.meanCalls x (m-1) i := by
    rw [← RetainedAccounting.sum_block_coordinates X.stage (X.meanCalls x (m-1)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := tau_le_certificate (X.kernel_certificate S hS hδ hL hrisk x j (m-1)
      (by omega) le_rfl hf)
    simpa only [certificateMass, ← Finset.mul_sum] using h
  rw [div_mul_eq_mul_div, le_div_iff₀ hLp] at hc
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Experiment
end
end PaperMath.Observation
