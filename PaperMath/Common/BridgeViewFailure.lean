module

public import PaperMath.Common.BridgeViewTotals
public import PaperMath.Appendix.B6Views

/-! Identify the probability missing from a reached stage with a first failure on the original path. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def hit : Family X 1 := fun i x => {
  reward := correct (X.answer x i.val)
  bounds := by
    rintro (_|r)
    · simp [correct]
    cases r with
    | pending => simp [correct]
    | chosen u K o => simp only [correct]; split <;> norm_num
  support := by
    rintro (_|r) h
    · rfl
    cases r with
    | pending => rfl
    | chosen u K o =>
      have hn : u ≠ X.answer x i.val := fun he => h K o (by rw [he])
      simp [correct,hn] }

variable (hb : ∀ j, stageWidth X.stage j ≤ 4)

theorem error_eq (v : Point A E ι m) :
    (realized X hb v).error = 1 - ⨆ k, effect X (hit X) k v := rfl

theorem error_measurable : Measurable (fun v => (realized X hb v).error) := by
  simp only [error_eq]
  exact measurable_const.sub (Measurable.iSup fun k => local_measurable X k (lift (pay X (hit X))))

theorem success_int :
    Integrable (fun v => ⨆ k, effect X (hit X) k v) (views X) :=
  (finite_limit (effect X (hit X)) (fun k => local_measurable X k _)
    (effect_int X (hit X)) (fun k v => (effect_bounds X (hit X) k v).1)
    (effect_mono X (hit X)) (effect_le X (hit X))).2.1

theorem error_int : Integrable (fun v => (realized X hb v).error) (views X) :=
  (integrable_const 1).sub (success_int X)

def here (j : Fin m) (x : Word ι) : Set (Sample A E ι) :=
  {z | (arrival X z x j.val).isSome = true}

theorem here_measurable (j : Fin m) (x : Word ι) : MeasurableSet (here X j x) :=
  arrival_measurable X x j.val (fun r => r.isSome = true)

theorem before (z : Sample A E ι) (j : Fin m) (x : Word ι) :
    z ∈ here X j x ↔ ∀ i : Fin m, i < j → z ∈ X.G x i.val := by
  change (arrival X z x j.val).isSome = true ↔ _
  cases hj : j.val with
  | zero => exact ⟨fun _ i h => by omega,fun _ => rfl⟩
  | succ n =>
    rw [arrives_iff]
    refine ⟨fun h i hi => X.P.success_subset_earlier _ _ _ _ (by omega) _ h,?_⟩
    intro h
    exact h ⟨n,by omega⟩ (by change n < j.val; omega)

theorem failed (z : Sample A E ι) (j : Fin m) (x : Word ι) :
    (here X j x).indicator (1 : Sample A E ι → ℝ) z - actual X (hit X) j x z =
      (X.firstFailure x j).indicator (1 : Sample A E ι → ℝ) z := by
  by_cases h : z ∈ X.G x j.val
  · have ha := (before X z j x).mpr (fun i hi =>
      X.P.success_subset_earlier _ _ _ _ (Nat.le_of_lt hi) _ h)
    obtain ⟨k,H,o,_,he⟩ := X.P.successTrace_witness _ _ _ _ z h
    have hn : z ∉ X.firstFailure x j := fun hz => hz.1 h
    simp [ha,hn,actual,hit,record,he,correct]
  · have he : record X x j.val z = none := by
      rw [record,Rules.successTrace,ite_eq_right h]
    have hi : z ∈ X.firstFailure x j ↔ z ∈ here X j x := by
      simp only [firstFailure,Set.mem_inter_iff,Set.mem_compl_iff,h,not_false_eq_true,
        true_and,Set.mem_iInter,before]
    simp [actual,he,Test.none,Set.indicator,hi]

theorem views_eq :
    (views X).real Set.univ =
      ∑ j : Fin m, ∑ x : Word ι, prior x * X.μ.real (here X j x) := by
  have hi : Integrable (fun _ => (1:ℝ)) (views X) := integrable_const _
  have he := integral_views X _ hi
  rw [integral_const,smul_eq_mul,mul_one] at he
  have hm : mix X (fun _ => 1) = fun z =>
      ∑ j : Fin m, ∑ x : Word ι, prior x * (here X j x).indicator (1 : Sample A E ι → ℝ) z := by
    funext z
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : (arrival X z x j.val).isSome = true <;> simp [weight,h,Set.indicator,here]
  have h₁ : Integrable (1 : Sample A E ι → ℝ) X.μ := integrable_const _
  have h (j x) := (h₁.indicator
    (here_measurable X j x)).const_mul (prior x)
  rw [he,hm,integral_finsetSum _ fun j _ => integrable_finsetSum _ fun x _ => h j x]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ fun x _ => h j x]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_const_mul,integral_indicator_one (here_measurable X j x)]

theorem failure_total :
    (∫ v, (realized X hb v).error ∂views X) =
      ∑ x : Word ι, prior x * ∑ j, X.μ.real (X.firstFailure x j) := by
  simp only [error_eq]
  rw [integral_sub (integrable_const _) (success_int X),effect_total,integral_const,
    smul_eq_mul,mul_one,views_eq,amount,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h₁ : Integrable (1 : Sample A E ι → ℝ) X.μ := integrable_const _
  rw [← mul_sub,← integral_indicator_one (here_measurable X j x),
    ← integral_sub (h₁.indicator (here_measurable X j x))
      (actual_int X (hit X) j x),← integral_indicator_one (X.measurable_firstFailure x j)]
  exact congrArg (fun a => prior x * a) (integral_congr_ae
    (Eventually.of_forall fun z => failed X z j x))

theorem error_bound {δ : ℝ} (hr : X.Reliable δ) :
    (∫ v, (realized X hb v).error ∂views X) ≤ δ := by
  rw [failure_total]
  apply le_trans (b := ∑ x : Word ι, prior x * δ)
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (X.appendix_B52_failure hr x) (prior_pos x).le
  rw [← Finset.sum_mul,prior_sum,one_mul]

end Opening
end ViewTest

end
end PaperMath.Bridge
