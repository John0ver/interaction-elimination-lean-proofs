module

public import PaperMath.Common.BridgeViewFresh

/-! Integrate the fresh continuation first over hidden data and then over actual views. -/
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

variable (x : Word ι) (j k : ℕ) (f : Result ι → ℝ) (z : Sample A E ι)

/-- Evaluate only on actual arrival, before averaging over the hidden word. -/
def again := match arrival X z x j with
  | some (H,o) => fresh X z.1 x j k H o f
  | none => 0

theorem again_measurable : Measurable (again X x j k f) := by
  have : Countable (PublicEvent (BlockAnswer ι)) := event_countable
  apply choose_measurable (r := fun z => arrival X z x j)
    (fun q => arrival_measurable X x j (fun a => a = q))
  rintro (_ | ⟨H,o⟩)
  · refine ⟨fun _ => 0,measurable_const,?_⟩
    intro v hv
    simp [again,hv]
  · refine ⟨_,(fresh_measurable X x j k H o f).comp
      (measurable_fst (β := ℕ → ι → Bool)),?_⟩
    intro v hv
    simp [again,hv]

variable {M : ℝ}

theorem again_bounds (hf : ∀ r, 0 ≤ f r ∧ f r ≤ M) :
    0 ≤ again X x j k f z ∧ again X x j k f z ≤ M := by
  cases h : arrival X z x j with
  | none => simp [again,h,(hf none).1.trans (hf none).2]
  | some q =>
    simp only [again,h]
    exact fresh_bounds X _ _ _ _ _ _ _ hf

theorem again_int (hf : ∀ r, 0 ≤ f r ∧ f r ≤ M) : Integrable (again X x j k f) X.μ := by
  refine (integrable_const M).mono' (again_measurable X x j k f).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (again_bounds X x j k f u hf).1]
    exact (again_bounds X x j k f u hf).2

abbrev Global (ι : Type*) (m : ℕ) := Fin m → Word ι → Result ι → ℝ

def lift (g : Global ι m) : Payoff ι m := fun i y _ => g i y

variable (g : Global ι m) (hg : ∀ i y r, 0 ≤ g i y r ∧ g i y r ≤ M)

include hg in
theorem lift_int : Integrable (localMean X k (lift g)) (views X) := by
  refine (integrable_const M).mono' (local_measurable X k (lift g)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro v
  have h (y) :
      0 ≤ run X v.1.1 y k (lift g) v.2.1 (state X v.1 v.2.1 v.2.2) ∧
      run X v.1.1 y k (lift g) v.2.1 (state X v.1 v.2.1 v.2.2) ≤ M :=
    fresh_bounds X _ _ _ _ _ _ _ (hg _ _)
  unfold localMean
  rw [Real.norm_of_nonneg (integral_nonneg fun y => (h y).1)]
  apply (integral_mono Integrable.of_finite (integrable_const M) (fun y => (h y).2)).trans_eq
  rw [integral_const,probReal_univ,one_smul]

theorem lift_mix :
    mix X (localMean X k (lift g)) z =
    ∑ i : Fin m, ∑ y, prior y * again X y i.val k (g i y) z := by
  apply Finset.sum_congr rfl
  intro i _
  apply (disintegrate X z i (fun q y => run X z.1 y k (lift g) i q)).trans
  apply Finset.sum_congr rfl
  intro y _
  cases h : arrival X z y i.val with
  | none => simp [weight,again,h]
  | some q =>
    rw [state_eq X z i y h]
    simp [again,h,weight,run,lift]

include hg in
theorem lift_integral :
    (∫ v, localMean X k (lift g) v ∂views X) =
      ∑ i : Fin m, ∑ y, prior y * ∫ z, again X y i.val k (g i y) z ∂X.μ := by
  have h (i : Fin m) (y) := (again_int X y i.val k (g i y) (hg i y)).const_mul (prior y)
  rw [integral_views X _ (lift_int X k g hg)]
  simp only [lift_mix]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun y _ => h i y]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun y _ => h i y]
  simp only [integral_const_mul]

end Opening
end ViewTest

end
end PaperMath.Bridge
