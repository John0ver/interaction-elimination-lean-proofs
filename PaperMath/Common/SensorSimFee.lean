module

public import PaperMath.Common.SensorPlayback

/-! F.6. Price each realized read by its exact number of primitive observations. Compare actual integrable fees for each word and in the worst case. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory Transcript Transcript.Protocol Fees Observation
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {U : Menu W s} (P : Model U f)

variable (b : Bool) (x : ι → ZMod 2)

def charge (z : Sample P.A P.E P.Key) : ℝ :=
  W.γ * ((P.C b).paid x z : ℝ) +
    W.w * ∑ k : P.Key, ((tools P k).cost : ℝ) * (countAt k ((P.C b).reads x z) : ℝ)

theorem charge_nonnegative (z : Sample P.A P.E P.Key) : 0 ≤ charge P b x z := by
  have := W.wpos
  have := W.γpos
  unfold charge
  positivity

theorem charge_bound (hs : 1 ≤ s) (z : Sample P.A P.E P.Key) :
    charge P b x z ≤ overhead s * (P.C b).bill W.w W.γ x z := by
  unfold charge Experiment.Ledger.bill
  rw [mul_add,mul_left_comm (overhead s) W.w,Finset.mul_sum (a := overhead s)]
  refine add_le_add (le_mul_of_one_le_left (mul_nonneg W.γpos.le (Nat.cast_nonneg _))
    (overhead_bounds hs).1) (mul_le_mul_of_nonneg_left ?_ W.wpos.le)
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right ((tools P k).cost_le hs) (Nat.cast_nonneg _)

theorem charge_integrable (hs : 1 ≤ s) : Integrable (charge P b x) (P.X b).μ := by
  have hm : Measurable (charge P b x) := by
    unfold charge
    refine Measurable.add (measurable_const.mul
      ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((P.C b).measurable_paid x))) ?_
    apply measurable_const.mul
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((P.C b).measurable_count x k))
  apply ((P.integrable b x).const_mul (overhead s)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (charge_nonnegative P b x z)]
    exact charge_bound P b x hs z

def profile (hs : 1 ≤ s) : Profile ι := fun y u =>
  ∫ z, charge P u y (project (tools P) z) ∂source P hs u

theorem mean_bound (hs : 1 ≤ s) : profile P hs x b ≤ overhead s * f x b := by
  have hi := charge_integrable P b x hs
  unfold profile
  rw [(integral_transport (simulation_law P hs b) hi).2,← P.actual b x,← integral_const_mul]
  exact integral_mono hi ((P.integrable b x).const_mul _) (charge_bound P b x hs)

theorem worst_bound (hs : 1 ≤ s) : worst (profile P hs) ≤ overhead s * worst f := by
  refine (worst_le _).mpr fun y u => (mean_bound P u y hs).trans ?_
  exact mul_le_mul_of_nonneg_left (le_worst f y u) (zero_le_one.trans (overhead_bounds hs).1)

end
end PaperMath.Sensors.Coupling
