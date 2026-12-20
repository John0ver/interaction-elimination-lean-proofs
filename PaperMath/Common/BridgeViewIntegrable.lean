module

public import PaperMath.Common.BridgeViewPosterior

/-! Integrability at every finite horizon from the original policy, even for tapes with non-atomic distributions. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem select {r : Ω → β} [Fintype β] (hr : ∀ b, MeasurableSet {w | r w = b})
    {g : Ω → ℝ} (h : ∀ b, ∃ f : Ω → ℝ, Integrable f μ ∧ ∀ w, r w = b → g w = f w) :
    Integrable g μ := by
  choose f hi he using h
  let F (b : β) := {w | r w = b}.indicator (f b)
  have ht : Integrable (fun w => ∑ b, F b w) μ :=
    integrable_finsetSum Finset.univ fun b _ => (hi b).indicator (hr b)
  apply ht.congr
  apply Eventually.of_forall
  intro w
  simp [F,Set.indicator,he (r w) w rfl]

variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (a : A) (j : Fin m) (k : ℕ)
  (H : Public ι) (o : List (ι × Bool))

/-- At fixed public and agent state, a finite continuation only reads a
finite collection of measurable expert decisions. No bound on the output
function or countability of the tape space is required. -/
theorem tape (x : ι → ZMod 2) (z : Ω → E) (hz : Measurable z)
    (f : Option (PrefixTrace ι (BlockAnswer ι)) → ℝ) :
    Integrable (fun w => (X.P.actualTrace a (X.M.mulVec x) (z w) (X.answer x) j.val k H o).mean
      X.p (observedBits x) f) μ := by
  induction k generalizing H o with
  | zero =>
    simp only [Rules.actualTrace,mean_terminal]
    exact integrable_const _
  | succ k ih =>
    let key (w : Ω) := (X.P.expertAbandons (X.M.mulVec x) (z w) H,
      X.P.expertBit (X.M.mulVec x) (z w) H)
    have hk (q) : MeasurableSet {w | key w = q} := by
      rcases q with ⟨b,c⟩
      simp only [key,Prod.mk.injEq,Set.ofPred_and]
      exact ((X.measurable.abandon _ _ b).preimage hz).inter
        ((X.measurable.bit _ _ c).preimage hz)
    apply select hk
    rintro ⟨b,c⟩
    simp only [key,Prod.mk.injEq]
    cases b with
    | true =>
      refine ⟨fun _ => f none,integrable_const _,?_⟩
      rintro w ⟨hb,_⟩
      simp only [Rules.actualTrace,hb,ite_true,mean_terminal]
    | false =>
      cases ha : X.P.agent a H o with
      | abandon =>
        refine ⟨fun _ => f none,integrable_const _,?_⟩
        rintro w ⟨hb,_⟩
        simp [Rules.actualTrace,hb,ha,mean_terminal]
      | stall =>
        refine ⟨fun _ => f (some .pending),integrable_const _,?_⟩
        rintro w ⟨hb,_⟩
        simp [Rules.actualTrace,hb,ha,mean_terminal]
      | query i =>
        by_cases h : X.P.allowed H i = true
        · refine ⟨_,integrable_finsetSum Finset.univ fun d =>
            fun _ => (ih H (o ++ [(i,d)])).const_mul
              (responseMass (X.p i) (observedBits x i) d),?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,mean_query]
        · refine ⟨fun _ => f none,integrable_const _,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,mean_terminal]
      | sendBit d =>
        by_cases h : X.P.parser H = .agent
        · refine ⟨_,ih (H ++ [.paid .agent d]) o,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h]
        · refine ⟨fun _ => f none,integrable_const _,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,mean_terminal]
      | takeExpertBit =>
        by_cases h : X.P.parser H = .expert
        · refine ⟨_,ih (H ++ [.paid .expert c]) o,?_⟩
          rintro w ⟨hb,hc⟩
          simp [Rules.actualTrace,hb,ha,h,hc]
        · refine ⟨fun _ => f none,integrable_const _,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,mean_terminal]
      | submit d =>
        by_cases h : completed H = j.val
        · refine ⟨fun _ => f (some (.chosen d H o)),integrable_const _,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,mean_terminal]
        by_cases hd : d = X.answer x (completed H)
        · refine ⟨_,ih (H ++ [.submitted d]) o,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,hd]
        · refine ⟨fun _ => f none,integrable_const _,?_⟩
          rintro w ⟨hb,_⟩
          simp [Rules.actualTrace,hb,ha,h,hd,mean_terminal]

theorem mixed (x : Ω → ι → ZMod 2) (z : Ω → E)
    (hx : ∀ y, MeasurableSet {w | x w = y}) (hz : Measurable z)
    (f : (ι → ZMod 2) → Option (PrefixTrace ι (BlockAnswer ι)) → ℝ) :
    Integrable (fun w => (X.P.actualTrace a (X.M.mulVec (x w)) (z w) (X.answer (x w)) j.val
      k H o).mean X.p (observedBits (x w)) (f (x w))) μ := by
  apply select hx
  intro y
  refine ⟨_,tape X a j k H o y z hz (f y),?_⟩
  intro w hw
  rw [hw]

end ViewTest

end
end PaperMath.Bridge
