module

public import PaperMath.Common.TranscriptAverage
public import PaperMath.Common.TranscriptSuccess

/-! The finite comparison is expressed using the true probability of failure
over all stages. It also applies to signatures with arbitrary future tails. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {ι β T A E : Type*} [Fintype ι] [Countable β]
  [MeasurableSpace A] [MeasurableSpace E]
variable (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
variable {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

namespace Rules

omit [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E] in
/-- A finite prefix can incur loss only on a path that fails the full chain.
An unfinished prefix is assigned zero loss. -/
theorem loss_le_failure (P : Rules ι β T A E) (t : T) (u : ℕ → β)
    (last j : ℕ) (hj : j ≤ last) (n : ℕ) (x : ι → Bool) (z : Sample A E ι) :
    prefixLoss (u j) (P.finiteOutcome z.1.1 t z.1.2 u j n z.2 x) ≤
      (P.eventualEvent t u last x (some (.chosen (u last))))ᶜ.indicator (1 : Sample A E ι → ℝ) z := by
  by_cases hz : z ∈ P.eventualEvent t u last x (some (.chosen (u last)))
  · rw [Set.indicator_of_notMem (show z ∉ (P.eventualEvent t u last x
        (some (.chosen (u last))))ᶜ from fun h => h hz)]
    obtain ⟨m,hm⟩ := P.success_subset_earlier t u last j hj x hz
    by_cases hpending : P.finiteOutcome z.1.1 t z.1.2 u j n z.2 x = some .pending
    · rw [hpending,prefixLoss_pending]
    have h1 := P.finiteOutcome_stable z.1.1 t z.1.2 u j z.2 x (le_max_left n m) hpending
    have h2 := P.finiteOutcome_stable z.1.1 t z.1.2 u j z.2 x (le_max_right n m)
      (by rw [hm]; simp)
    rw [← h1,h2,hm]
    simp [prefixLoss]
  · rw [Set.indicator_of_mem (show z ∈ (P.eventualEvent t u last x
        (some (.chosen (u last))))ᶜ from hz)]
    exact prefixLoss_le_one _ _

theorem risk_prefix_bound (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (u : ℕ → β) (last j : ℕ) (hj : j ≤ last) (n : ℕ) (x : ι → Bool) :
    (∫ ae, (P.actual ae.1 t ae.2 u j n [] []).mean p x (prefixLoss (u j)) ∂μA.prod μE) ≤
      (law μA μE hp hp').real (P.eventualEvent t u last x (some (.chosen (u last))))ᶜ := by
  rw [(P.loss_expectation μA μE hp hp' hm t u j n x).2]
  have hc := (P.measurableSet_eventualEvent hm t u last x (some (.chosen (u last)))).compl
  rw [← integral_indicator_one hc]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun _ => prefixLoss_nonneg _ _
  · exact (integrable_const 1).indicator hc
  · exact Eventually.of_forall (P.loss_le_failure t u last j hj n x)

theorem finite_retained_comparison (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (tx ty : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last) (n : ℕ)
    (x y D : ι → Bool) (keep : History β → Prop)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j)
    (hc : P.Covers j x y D) (C : Set E) (hC : MeasurableSet C)
    (hmatch : ∀ ex ey, ey ∈ C → P.Matches tx ty ex ey keep [])
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8) :
    μE.real C * (∫ z, retained D keep (u j) (P.finiteTrace z.1.1 tx z.1.2 u j n z.2 x)
      ∂law μA μE hp hp') ≤
      (law μA μE hp hp').real (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ := by
  have hf := P.trace_expectation μA μE hp hp' hm tx u j n x (retained D keep (u j))
    (fun z => by
      have h := retained_bounds D keep (u j) z
      rw [abs_of_nonneg h.1]; exact h.2)
  have hg := P.loss_expectation μA μE hp hp' hm ty v j n y
  rw [← hf.2]
  apply le_trans _ (P.risk_prefix_bound μA μE hp hp' hm ty v last j hj n y)
  apply independent_expert_average μA μE _ _ hf.1 hg.1
    (fun z => QueryTree.mean_nonneg hp hp' y _ _ (prefixLoss_nonneg _)) C hC
  intro a ex ey hey
  simpa only [tally, List.countP_nil, pow_zero, one_mul] using
    P.same_prefix_transfer a tx ty ex ey u v j n [] [] x y D keep hprev hdiff hc
      (by simp [completed]) (hmatch ex ey hey) hp8 hp38

omit [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E] in
/-- Successful paths with a given full signature keep the same weight when
projected to the earlier submission. Other paths contribute no weight. -/
theorem signed_retained_le (P : Rules ι β T A E) (t : T) (u : ℕ → β)
    (last j : ℕ) (hj : j ≤ last) (n : ℕ) (x D : ι → Bool) (hD : P.EndsAt j D)
    (s : List SignatureEvent) (script : History β)
    (hs : P.decodePrefix u j [] s = some script) (z : Sample A E ι) :
    retained D (fun H => signature (H ++ [.submitted (u last)]) = s) (u last)
      (P.finiteTrace z.1.1 t z.1.2 u last n z.2 x) ≤
    retained D (fun H => H = script) (u j) (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x) := by
  have hn := (retained_bounds D (fun H => H = script) (u j)
    (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)).1
  cases he : P.finiteTrace z.1.1 t z.1.2 u last n z.2 x with
  | none => exact hn
  | some b =>
    cases b with
    | pending => exact hn
    | chosen v H obs =>
      simp only [retained]
      split
      · rename_i h
        obtain ⟨hv,hsg⟩ := h
        subst v
        obtain ⟨π,obsj,hdec,_,_,hj',ht⟩ := P.project_signed_trace z.1.1 t z.1.2
          u last j hj D hD n z.2 x H obs he
        rw [hsg,hs] at hdec
        cases Option.some.inj hdec
        simp [hj',ht]
      · exact hn

/-- Expert compatibility as a function of the record alone, for the given
preceding truths and paid/completion signature. -/
def alpha (P : Rules ι β T A E) (μE : Measure E) (u : ℕ → β) (j : ℕ)
    (s : List SignatureEvent) (t : T) : ℝ :=
  match P.decodePrefix u j [] s with
  | none => 0
  | some script => μE.real {e | P.Compatible t e [] script}

omit [Fintype ι] [Countable β] [MeasurableSpace A] [IsProbabilityMeasure μE] in
theorem alpha_previous (P : Rules ι β T A E) (u v : ℕ → β) (j : ℕ)
    (hprev : ∀ k, k < j → u k = v k) (s : List SignatureEvent) :
    P.alpha μE u j s = P.alpha μE v j s := by
  funext t
  unfold alpha
  rw [P.decodePrefix_congr u v j hprev [] (by simp [completed]) s]

omit [Fintype ι] [Countable β] [MeasurableSpace A] in
theorem alpha_bounds (P : Rules ι β T A E) (u : ℕ → β) (j : ℕ)
    (s : List SignatureEvent) (t : T) :
    0 ≤ P.alpha μE u j s t ∧ P.alpha μE u j s t ≤ 1 := by
  unfold alpha
  split
  · norm_num
  · refine ⟨measureReal_nonneg, ?_⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])

omit [Countable β] in
theorem q_le_alpha (P : Rules ι β T A E) (tx : T) (u : ℕ → β)
    (last j : ℕ) (hj : j ≤ last) (x : ι → Bool) (s : List SignatureEvent) :
    (law μA μE hp hp').real (P.successWithSignature tx u last x s) ≤ P.alpha μE u j s tx := by
  unfold alpha
  cases hd : P.decodePrefix u j [] s with
  | none =>
    have hempty : P.successWithSignature tx u last x s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨π,hπ,_⟩ := P.signed_success_compatible_at tx u last j hj x s z hz
      rw [hd] at hπ
      contradiction
    simp [hempty]
  | some script =>
    let C := {e | P.Compatible tx e [] script}
    have hsub : P.successWithSignature tx u last x s ⊆
        ((Set.univ : Set A) ×ˢ C) ×ˢ (Set.univ : Set (ℕ → ι → Bool)) := by
      intro z hz
      obtain ⟨π,hπ,_,hc⟩ := P.signed_success_compatible_at tx u last j hj x s z hz
      rw [hd] at hπ
      cases Option.some.inj hπ
      exact ⟨⟨Set.mem_univ _,hc⟩,Set.mem_univ _⟩
    apply (measureReal_mono hsub).trans_eq
    simp [law,TranscriptNoise.masterLaw,Measure.real,Measure.prod_prod,C]

theorem retained_integrable (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (u : ℕ → β) (j n : ℕ) (x D : ι → Bool) (keep : History β → Prop) :
    Integrable (fun z : Sample A E ι =>
      retained D keep (u j) (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)) (law μA μE hp hp') := by
  apply (integrable_const (1 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    intro S _
    exact P.measurable_actualTrace_test (Ω := Sample A E ι) hm
      (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
      t u j x (fun v => retained D keep (u j) v ∈ S) n [] [] Prod.snd measurable_snd
  · apply Eventually.of_forall
    intro z
    have h := retained_bounds D keep (u j) (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

theorem finite_signed_comparison (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (tx ty : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last) (n : ℕ)
    (x y D : ι → Bool) (s : List SignatureEvent)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j)
    (hc : P.Covers j x y D) (hD : P.EndsAt j D)
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8) :
    P.alpha μE u j s ty *
      (∫ z, retained D (fun H => signature (H ++ [.submitted (u last)]) = s) (u last)
        (P.finiteTrace z.1.1 tx z.1.2 u last n z.2 x) ∂law μA μE hp hp') ≤
      (law μA μE hp hp').real (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ := by
  unfold alpha
  cases hs : P.decodePrefix u j [] s with
  | none => simpa only [zero_mul] using (measureReal_nonneg (μ := law μA μE hp hp')
      (s := (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ))
  | some script =>
    have hmatch : ∀ ex ey, P.Compatible ty ey [] script →
        P.Matches tx ty ex ey (fun H => H = script) [] := by
      intro ex ey hy tail _ hk
      simp only [List.nil_append] at hk
      rwa [hk]
    apply le_trans _ (P.finite_retained_comparison μA μE hp hp' hm tx ty u v last j hj n
      x y D (fun H => H = script) hprev hdiff hc _
      (P.measurableSet_compatible hm ty [] script) hmatch hp8 hp38)
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    exact integral_mono (P.retained_integrable μA μE hp hp' hm tx u last n x D _)
      (P.retained_integrable μA μE hp hp' hm tx u j n x D _)
      (P.signed_retained_le tx u last j hj n x D hD s script hs)

end Rules
end
end PaperMath.Transcript.Protocol
