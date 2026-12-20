module

public import PaperMath.Common.SensorCase

/-! B.9 and E.3 for the allocated counts. Prefix counts are dominated pathwise even when a later submission fails. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

variable [MeasurableSpace A] [MeasurableSpace E]

section
open MeasureTheory Filter
open Transcript.Protocol
namespace Experiment
variable (X : Experiment ι ρ I A E m)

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

section
open MeasureTheory Filter
open Transcript.Protocol
namespace Experiment
variable (X : Experiment ι ρ I A E m)

/-- Almost sure records of actual calls and paid symbols. A successful prefix
occurs at the beginning of the same path's observation list, including when
that path fails later. No relation between the costs of different worlds is
imposed. Null sets of divergent paths can be given arbitrary finite counts. -/
structure Ledger where
  reads : (ι → ZMod 2) → Sample A E I → List (I × Bool)
  paid : (ι → ZMod 2) → Sample A E I → ℕ
  measurable_count : ∀ x i, Measurable fun z => countAt i (reads x z)
  measurable_paid : ∀ x, Measurable (paid x)
  records : ∀ x, ∀ᵐ z ∂X.μ, ∀ j, j ≤ m-1 → ∀ n H obs,
    X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j n z.2 (X.data x) =
      some (.chosen (X.answer x j) H obs) →
    (obs <+: reads x z) ∧ (j = m-1 → obs = reads x z ∧ paidLength H = paid x z)

namespace Ledger
variable {X} (C : X.Ledger)

def queries (x : ι → ZMod 2) (z : Sample A E I) (i : ι) : ℕ :=
  spread X.cover (fun k => countAt k (C.reads x z)) i

def fee (w γ : ℝ) (x : ι → ZMod 2) (z : Sample A E I) : ℝ :=
  γ * (C.paid x z : ℝ) + w * ∑ i, (C.queries x z i : ℝ)

def Budget (w γ K : ℝ) : Prop :=
  ∀ x, Integrable (C.fee w γ x) X.μ ∧ (∫ z, C.fee w γ x z ∂X.μ) ≤ K

def meanQueries (x : ι → ZMod 2) (i : ι) : ℝ := ∫ z, (C.queries x z i : ℝ) ∂X.μ

def meanPaid (x : ι → ZMod 2) : ℝ := ∫ z, (C.paid x z : ℝ) ∂X.μ

theorem prefix_le (x : ι → ZMod 2) (j : ℕ) (hj : j ≤ m-1) (i : ι) :
    ∀ᵐ z ∂X.μ, (X.calls x j z i : ℝ) ≤ (C.queries x z i : ℝ) := by
  filter_upwards [C.records x] with z hz
  apply Nat.cast_le.mpr
  by_cases h : z ∈ X.G x j
  · obtain ⟨n,H,obs,he,htrace⟩ := X.P.successTrace_witness _ _ _ _ z h
    obtain ⟨l,hl⟩ := (hz j hj n H obs he).1
    apply spread_mono
    intro k
    simp [Rules.successCalls, htrace, successReads, ← hl, countAt, tally]
  · unfold G at h
    apply spread_mono
    intro k
    simp [Rules.successCalls, Rules.successTrace, h, successReads, countAt, tally]

theorem measurable_queries (x : ι → ZMod 2) (i : ι) :
    Measurable (fun z => C.queries x z i) := by
  apply Finset.measurable_sum
  intro k _
  by_cases hi : i ∈ X.cover k
  · simpa only [hi, ite_true] using C.measurable_count x k
  · simp only [hi, ite_false]
    exact measurable_const

variable {w γ K : ℝ}

theorem queries_integrable (hw : 0 < w) (hg : 0 ≤ γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) (i : ι) : Integrable (fun z => (C.queries x z i : ℝ)) X.μ := by
  refine ((hK x).1.div_const w).mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (C.measurable_queries x i)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), le_div_iff₀ hw, mul_comm]
  have h := Finset.single_le_sum (f := fun k => (C.queries x z k : ℝ))
    (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  exact le_trans (mul_le_mul_of_nonneg_left h hw.le)
    (le_add_of_nonneg_left (mul_nonneg hg (Nat.cast_nonneg _)))

theorem paid_integrable (hw : 0 ≤ w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) : Integrable (fun z => (C.paid x z : ℝ)) X.μ := by
  refine ((hK x).1.div_const γ).mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (C.measurable_paid x)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), le_div_iff₀ hg, mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg hw (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem prefix_integrable (hw : 0 < w) (hg : 0 ≤ γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) (j : ℕ) (hj : j ≤ m-1) : X.FiniteCalls x j := by
  intro i
  refine (C.queries_integrable hw hg hK x i).mono'
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (X.measurable_calls x j i)).aestronglyMeasurable ?_
  filter_upwards [C.prefix_le x j hj i] with z hz
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem budget_split (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) :
    γ * C.meanPaid x + w * ∑ i, C.meanQueries x i ≤ K := by
  have h := (hK x).2
  have hp := C.paid_integrable hw.le hg hK x
  have hq := C.queries_integrable hw hg.le hK x
  unfold fee at h
  rw [integral_add (hp.const_mul _) ((integrable_finsetSum _ (fun i _ => hq i)).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hq i)] at h
  exact h

end Ledger
end Experiment
end

section
open MeasureTheory Filter
open Transcript.Protocol
namespace Experiment.Ledger
variable {X : Experiment ι ρ I A E m} (C : X.Ledger)
variable {w γ K δ : ℝ}

/-- The actual expected counts are simultaneous certificate weights. For
block j use only the success event through j, before any later feedback. -/
theorem actual_certificate (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) (j : Fin m) :
    IsCertificate 0 (orthogonal (stageKnowledge (rowSpace S) X.stage j.val) :
      Set ({i // (X.stage i).val = j.val} → ZMod 2))
        (fun i => (2 * Real.log 7 / Real.log (1/δ)) * C.meanQueries x i.val) := by
  have hLp : 0 < Real.log (1/δ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hj : j.val ≤ m-1 := by omega
  have hf := C.prefix_integrable hw hg.le hK x j.val hj
  have hc := X.kernel_certificate S hS hδ hL hrisk x j j.val le_rfl hj hf
  have hmono (i : ι) : X.meanCalls x j.val i ≤ C.meanQueries x i :=
    integral_mono_ae (hf i) (C.queries_integrable hw hg.le hK x i) (C.prefix_le x j.val hj i)
  constructor
  · intro i
    exact le_trans (hc.1 i) (mul_le_mul_of_nonneg_left (hmono i.val) (by positivity))
  · intro y hy hne
    exact le_trans (hc.2 y hy hne) (Finset.sum_le_sum
      fun i _ => mul_le_mul_of_nonneg_left (hmono i.val) (by positivity))

theorem actual_observation_lower (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) :
    (w * Real.log (1/δ)) / (2 * Real.log 7) * workflowTker S X.stage ≤
      w * ∑ i, C.meanQueries x i := by
  have hLp : 0 < Real.log (1/δ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hc : workflowTker S X.stage ≤
      (2 * Real.log 7 / Real.log (1/δ)) * ∑ i, C.meanQueries x i := by
    rw [← RetainedAccounting.sum_block_coordinates X.stage (C.meanQueries x), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := tau_le_certificate (C.actual_certificate S hS hw hg hK hδ hL hrisk x j)
    simpa only [certificateMass, ← Finset.mul_sum] using h
  rw [div_mul_eq_mul_div, le_div_iff₀ hLp] at hc
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc hw.le]

theorem fee_with_communication (S : Matrix κ ι (ZMod 2)) (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hδ : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (x : ι → ZMod 2) :
    γ * C.meanPaid x + (w * Real.log (1/δ)) / (2 * Real.log 7) * workflowTker S X.stage ≤ K :=
  (add_le_add_right (C.actual_observation_lower S hS hw hg hK hδ hL hrisk x) _).trans
    (C.budget_split hw hg hK x)

/-- B.6 and its consequence in the price window. The two geometric parts
are `Observation.appendix_B7` and `Observation.appendix_B7_sum`. -/
theorem appendix_B1 (hR : 16 ≤ Fintype.card ι) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) (hδ : 0 < δ)
    (hL : Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1/δ)) (hrisk : X.Reliable δ) :
    (w * Real.log (1/δ)) / (2 * Real.log 7) * workflowTker X.M X.stage ≤ K ∧
    (γ / 2 ≤ w * Real.log (1/δ) → γ * workflowTker X.M X.stage / (4 * Real.log 7) ≤ K) := by
  have h := C.fee_with_communication X.M X.full_record_bits hw hg hK hδ
    (log_seventeen_le hR hL) hrisk 0
  have hn : 0 ≤ C.meanPaid 0 := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have hl := (le_add_of_nonneg_left (mul_nonneg hg.le hn)).trans h
  refine ⟨hl,fun hp => le_trans ?_ hl⟩
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  calc
    _ = (γ / 2) / (2 * Real.log 7) * workflowTker X.M X.stage := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity))
      (workflowTker_nonneg _ _)

end Experiment.Ledger
end

end
end PaperMath.Sensors
