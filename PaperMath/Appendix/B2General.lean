module

public import PaperMath.Common.TranscriptComparison

/-! B.2 on arbitrary independent probability spaces. The explicit compatibility
factor uses only the expert record and the decoded public script. The common
sample contains the original private tapes and the infinite observation noise. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {ι β T A E : Type*}

/-- The query list read from the actual complete success trace. It is set to
the empty list outside success, where the retained integrals vanish. -/
def successReads : Option (PrefixTrace ι β) → List (ι × Bool)
  | some (.chosen _ _ obs) => obs
  | _ => []

def countAt (i : ι) (obs : List (ι × Bool)) : ℕ :=
  tally (fun k => decide (k = i)) obs

theorem tally_eq_sum [Fintype ι] (D : ι → Bool) (obs : List (ι × Bool)) :
    tally D obs = ∑ i ∈ Finset.univ.filter (fun k => D k = true), countAt i obs := by
  induction obs using List.reverseRecOn with
  | nil => simp [tally,countAt]
  | append_singleton obs ib ih =>
    rcases ib with ⟨i,b⟩
    rw [tally_snoc, ih]
    simp only [countAt,tally_snoc,Finset.sum_add_distrib,decide_eq_true_eq]
    by_cases hi : D i = true <;> simp [hi]

def currentDifference (stage : ι → ℕ) (j : ℕ) (x y : ι → Bool) (i : ι) : Bool :=
  decide (stage i = j ∧ x i ≠ y i)

namespace Rules

/-- Current-block access is a structural constraint on possible queries. -/
def LocalQueries (P : Rules ι β T A E) (stage : ι → ℕ) : Prop :=
  ∀ H i, P.allowed H i = true → stage i = completed H

theorem local_difference (P : Rules ι β T A E) (stage : ι → ℕ) (hloc : P.LocalQueries stage)
    (j : ℕ) (x y : ι → Bool) (hprev : ∀ i, stage i < j → x i = y i) :
    P.Covers j x y (currentDifference stage j x y) ∧ P.EndsAt j (currentDifference stage j x y) := by
  constructor
  · intro H i hH ha hxy
    have h := hloc H i ha
    have hs : stage i = j := by
      by_contra hn
      exact hxy (hprev i (by omega))
    simp [currentDifference,hs,hxy]
  · intro H i hH ha
    have h := hloc H i ha
    simp [currentDifference, show stage i ≠ j by omega]

/-- Actual calls on successful paths, with no charge assigned to any
unobserved continuation. -/
def successCalls (P : Rules ι β T A E) (t : T) (u : ℕ → β) (last : ℕ)
    (x : ι → Bool) (z : Sample A E ι) (i : ι) : ℕ :=
  countAt i (successReads (P.successTrace t u last x z))

theorem signed_value (P : Rules ι β T A E) [Fintype ι] (t : T)
    (u : ℕ → β) (last : ℕ) (x D : ι → Bool) (s : List SignatureEvent) (z : Sample A E ι) :
    retained D (fun H => signature (H ++ [.submitted (u last)]) = s) (u last)
        (P.successTrace t u last x z) =
      (P.successWithSignature t u last x s).indicator (fun z =>
        (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true), P.successCalls t u last x z i)) z := by
  by_cases hz : z ∈ P.successWithSignature t u last x s
  · rw [Set.indicator_of_mem hz]
    obtain ⟨H,obs,he,hs⟩ := (P.successWithSignature_iff t u last x z s).mp hz
    simp [successCalls,he,successReads,retained,hs,tally_eq_sum]
  · rw [Set.indicator_of_notMem hz]
    cases he : P.successTrace t u last x z with
    | none => rfl
    | some v =>
      cases v with
      | pending => rfl
      | chosen b H obs =>
        simp only [retained]
        apply ite_eq_right
        rintro ⟨rfl,hs⟩
        exact hz ((P.successWithSignature_iff t u last x z s).mpr ⟨H,obs,he,hs⟩)

variable [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
variable (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
variable {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

/-- The exact signed comparison, with the factor α outside the expectation
and no finite cap on histories. -/
theorem signed_comparison (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (tx ty : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (x y D : ι → Bool) (s : List SignatureEvent)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j)
    (hc : P.Covers j x y D) (hD : P.EndsAt j D)
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8) :
    P.alpha μE u j s ty *
      (∫ z in P.successWithSignature tx u last x s,
        (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
          P.successCalls tx u last x z i) ∂law μA μE hp hp') ≤
      (law μA μE hp hp').real (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ := by
  let keep := fun H => signature (H ++ [PublicEvent.submitted (u last)]) = s
  have hf : ∀ b, (∀ H obs, b ≠ some (PrefixTrace.chosen (ι := ι) (u last) H obs)) →
      retained D keep (u last) b = 0 := by
    intro b h
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | pending => rfl
      | chosen v H obs =>
        simp only [retained]
        apply ite_eq_right
        rintro ⟨hv,_⟩
        exact h H obs (by rw [hv])
  have hb : ∀ b, |retained D keep (u last) b| ≤ 1 := by
    intro b
    have h := retained_bounds D keep (u last) b
    rw [abs_of_nonneg h.1]
    exact h.2
  have hlim := (P.success_integral_limit hm (law μA μE hp hp') tx u last x _ hf hb).const_mul
    (P.alpha μE u j s ty)
  have h := le_of_tendsto hlim (Eventually.of_forall fun n =>
    P.finite_signed_comparison μA μE hp hp' hm tx ty u v last j hj n x y D s hprev hdiff hc hD hp8 hp38)
  dsimp only [keep] at h
  simp_rw [P.signed_value tx u last x D s] at h
  rw [integral_indicator (P.measurableSet_successWithSignature hm tx u last x s)] at h
  exact h

/-- Lemma B.2, B.10–B.11, with zero-based ordered stages. The record map
is arbitrary, so in particular it may be the prescribed linear record Ax.
The answer includes the fixed private bit, if present. -/
theorem appendix_B2 (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (stage : ι → ℕ) (hloc : P.LocalQueries stage)
    (record : (ι → Bool) → T) (answer : (ι → Bool) → ℕ → β)
    (last j : ℕ) (hj : j ≤ last) (s : List SignatureEvent) (x : ι → Bool)
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8)
    {δ : ℝ} (hrisk : ∀ y, (law μA μE hp hp').real
      (P.eventualEvent (record y) (answer y) last y (some (.chosen (answer y last))))ᶜ ≤ δ) :
    (∀ t, 0 ≤ P.alpha μE (answer x) j s t ∧ P.alpha μE (answer x) j s t ≤ 1) ∧
    (∀ v : ℕ → β, (∀ k, k < j → answer x k = v k) →
      P.alpha μE (answer x) j s = P.alpha μE v j s) ∧
    (law μA μE hp hp').real (P.successWithSignature (record x) (answer x) last x s) ≤
      P.alpha μE (answer x) j s (record x) ∧
    ∀ y, (∀ i, stage i < j → x i = y i) →
      (∀ k, k < j → answer x k = answer y k) → answer x j ≠ answer y j →
      P.alpha μE (answer x) j s (record y) *
        (∫ z in P.successWithSignature (record x) (answer x) last x s,
          (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => stage i = j ∧ x i ≠ y i),
            P.successCalls (record x) (answer x) last x z i) ∂law μA μE hp hp') ≤ δ := by
  refine ⟨P.alpha_bounds μE (answer x) j s,
    fun v h => P.alpha_previous μE (answer x) v j h s,
    P.q_le_alpha μA μE hp hp' (record x) (answer x) last j hj x s,?_⟩
  intro y hy hprev hdiff
  obtain ⟨hc,hD⟩ := P.local_difference stage hloc j x y hy
  have h := P.signed_comparison μA μE hp hp' hm (record x) (record y) (answer x) (answer y)
    last j hj x y _ s hprev hdiff hc hD hp8 hp38
  simpa only [currentDifference,decide_eq_true_eq] using h.trans (hrisk y)

end Rules
end
end PaperMath.Transcript.Protocol
