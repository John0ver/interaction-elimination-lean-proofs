module

public import PaperMath.Common.BridgeViewResample
public import PaperMath.Common.BridgeViewFinite

/-! From conditional limits to actual total expenses on the original probability space. -/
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

open scoped Topology
abbrev Family (M : ℝ) := ∀ (i : Fin m) (x : Word ι), Test (X.answer x i.val) M

variable {M : ℝ} (T : Family X M)

def pay : Global ι m := fun i y => (T i y).reward

def effect (k : ℕ) := localMean X k (lift (pay X T))

def actual (i : Fin m) (x : Word ι) (z : Sample A E ι) :=
  (T i x).reward (record X x i.val z)

def amount := ∑ i, ∑ x, prior x * ∫ z, actual X T i x z ∂X.μ

theorem actual_int (i : Fin m) (x : Word ι) :
    Integrable (actual X T i x) X.μ :=
  final_int X x i.val (fun _ => T i x) (fun _ => measurable_const)

theorem effect_bounds (k : ℕ) (v : Point A E ι m) :
    0 ≤ effect X T k v ∧ effect X T k v ≤ M := by
  have h (y) :
      0 ≤ run X v.1.1 y k (lift (pay X T)) v.2.1 (state X v.1 v.2.1 v.2.2) ∧
      run X v.1.1 y k (lift (pay X T)) v.2.1 (state X v.1 v.2.1 v.2.2) ≤ M :=
    fresh_bounds X _ _ _ _ _ _ _ (T _ _).bounds
  unfold effect localMean
  refine ⟨integral_nonneg fun y => (h y).1,?_⟩
  apply (integral_mono Integrable.of_finite (integrable_const M) (fun y => (h y).2)).trans_eq
  rw [integral_const,probReal_univ,one_smul]

theorem effect_int (k : ℕ) : Integrable (effect X T k) (views X) :=
  lift_int X k (pay X T) (fun i x => (T i x).bounds)

theorem effect_mono (v : Point A E ι m) : Monotone fun k => effect X T k v :=
  local_increasing X (lift (pay X T)) (fun j x _ r => ((T j x).bounds r).1)
    (fun j x _ => (T j x).pending) v

theorem effect_bdd (v : Point A E ι m) : BddAbove (Set.range fun k => effect X T k v) := by
  refine ⟨M,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (effect_bounds X T k v).2

theorem effect_integral (k : ℕ) :
    (∫ v, effect X T k v ∂views X) =
      ∑ i : Fin m, ∑ x, prior x * ∫ z, again X x i.val k (T i x).reward z ∂X.μ :=
  lift_integral X k (pay X T) (fun i x => (T i x).bounds)

theorem effect_le (k : ℕ) : (∫ v, effect X T k v ∂views X) ≤ amount X T := by
  rw [effect_integral]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (between X x i.val k (T i x)).2 (prior_pos x).le

theorem effect_limit :
    Tendsto (fun k => ∫ v, effect X T k v ∂views X) atTop (𝓝 (amount X T)) := by
  simp only [effect_integral]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun x _ =>
    (again_limit X x i.val (T i x)).const_mul (prior x)

theorem effect_total :
    (∫ v, ⨆ k, effect X T k v ∂views X) = amount X T := by
  apply tendsto_nhds_unique _ (effect_limit X T)
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun k => (effect_int X T k).aestronglyMeasurable) (integrable_const _)
  · intro k
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (effect_bounds X T k v).1]
      exact (effect_bounds X T k v).2
  exact Eventually.of_forall fun v => tendsto_atTop_ciSup (effect_mono X T v) (effect_bdd X T v)

theorem amount_le (c : Word ι → Sample A E ι → ℝ)
    (hi : ∀ x, Integrable (c x) X.μ)
    (h : ∀ x, ∀ᵐ z ∂X.μ, ∑ i, actual X T i x z ≤ c x z) :
    amount X T ≤ ∑ x, prior x * ∫ z, c x z ∂X.μ := by
  rw [amount,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum,← integral_finsetSum _ fun i _ => actual_int X T i x]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_finsetSum _ fun i _ => actual_int X T i x) (hi x) (h x)) (prior_pos x).le

end Opening
end ViewTest

end
end PaperMath.Bridge
