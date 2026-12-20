module

public import PaperMath.Appendix.B2LinearRecord

/-! Same-tape comparison for B.8 and E.2. Abandonment is never assumed
invariant under a change of label-preserving world. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {ι β T A E : Type*}

namespace Rules

theorem compatible_of_bits (P : Rules ι β T A E) (tx ty : T) (e : E)
    (heq : ∀ H, P.expertBit tx e H = P.expertBit ty e H)
    (H script : History β) (h : P.Compatible tx e H script) : P.Compatible ty e H script := by
  induction script generalizing H with
  | nil => trivial
  | cons ev script ih =>
    cases ev with
    | submitted b => exact ih _ h
    | paid who b =>
      cases who with
      | agent => exact ih _ h
      | expert => exact ⟨(heq H).symm.trans h.1,ih _ h.2⟩

/-- Without a signature restriction a full success projects to an earlier
correct submission with the same number of differing-coordinate queries. -/
theorem retained_le_earlier (P : Rules ι β T A E) (t : T) (u : ℕ → β)
    (last j : ℕ) (hj : j ≤ last) (n : ℕ) (x D : ι → Bool) (hD : P.EndsAt j D)
    (z : Sample A E ι) :
    retained D (fun _ => True) (u last) (P.finiteTrace z.1.1 t z.1.2 u last n z.2 x) ≤
      retained D (fun _ => True) (u j) (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x) := by
  have hn := (retained_bounds D (fun _ => True) (u j)
    (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)).1
  cases he : P.finiteTrace z.1.1 t z.1.2 u last n z.2 x with
  | none => exact hn
  | some b =>
    cases b with
    | pending => exact hn
    | chosen v H obs =>
      by_cases hv : v = u last
      · subst v
        obtain ⟨_,_,_,_,_,h,ht⟩ := P.project_signed_trace z.1.1 t z.1.2 u last j hj D hD n z.2 x H obs he
        simp [h,retained,ht]
      · simpa only [retained,hv,false_and,ite_false] using hn

variable [Fintype ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
variable (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
variable {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)

/-- Paired private tapes at a common prefix. Neither the expert's record nor
the private-abandonment decision has to agree in the two worlds. -/
theorem same_tape_finite (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (tx ty : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last) (n : ℕ) (x y D : ι → Bool)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j) (hc : P.Covers j x y D)
    (keep : History β → Prop) (hmatch : ∀ e, P.Matches tx ty e e keep [])
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8) :
    (∫ z, retained D keep (u j) (P.finiteTrace z.1.1 tx z.1.2 u j n z.2 x) ∂law μA μE hp hp') ≤
      (law μA μE hp hp').real (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ := by
  have hf := P.trace_expectation μA μE hp hp' hm tx u j n x (retained D keep (u j))
    (fun z => by
      have h := retained_bounds D keep (u j) z
      rw [abs_of_nonneg h.1]; exact h.2)
  have hg := P.loss_expectation μA μE hp hp' hm ty v j n y
  rw [← hf.2]
  apply le_trans _ (P.risk_prefix_bound μA μE hp hp' hm ty v last j hj n y)
  apply integral_mono hf.1 hg.1
  intro ae
  simpa only [tally,List.countP_nil,pow_zero,one_mul] using
    P.same_prefix_transfer ae.1 tx ty ae.2 ae.2 u v j n [] [] x y D keep hprev hdiff hc
      (by simp [completed]) (hmatch ae.2) hp8 hp38

/-- The common proof for a prefix-success event and a full-success event.
Taking stop = j yields B.8 / E.2. Taking stop = last yields the lower
bound based on actual calls on successful complete paths. -/
theorem same_tape_comparison (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (tx ty : T) (u v : ℕ → β) (last stop j : ℕ) (hj : j ≤ last)
    (hstop : j ≤ stop) (x y D : ι → Bool)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j) (hc : P.Covers j x y D)
    (hD : P.EndsAt j D)
    (hbit : ∀ e H, P.expertBit tx e H = P.expertBit ty e H)
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8) :
    (∫ z in P.eventualEvent tx u stop x (some (.chosen (u stop))),
      (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => D i = true),
        P.successCalls tx u stop x z i) ∂law μA μE hp hp') ≤
      (law μA μE hp hp').real (P.eventualEvent ty v last y (some (.chosen (v last))))ᶜ := by
  let f := retained D (fun _ => True) (u stop)
  have hf : ∀ b, (∀ H obs, b ≠ some (PrefixTrace.chosen (ι := ι) (u stop) H obs)) →
      f b = 0 := by
    intro b h
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | pending => rfl
      | chosen v H obs =>
        simp only [f,retained]
        apply ite_eq_right
        rintro ⟨hv,_⟩
        exact h H obs (by rw [hv])
  have hb : ∀ b, |f b| ≤ 1 := by
    intro b
    have h := retained_bounds D (fun _ => True) (u stop) b
    rw [abs_of_nonneg h.1]; exact h.2
  have hmatch : ∀ e, P.Matches tx ty e e (fun _ => True) [] :=
    fun e tail h _ => P.compatible_of_bits tx ty e (hbit e) [] tail h
  have hlim := P.success_integral_limit hm (law μA μE hp hp') tx u stop x f hf hb
  rw [← integral_indicator (P.measurableSet_eventualEvent hm tx u stop x _)]
  apply le_trans _ (le_of_tendsto hlim (Eventually.of_forall fun n =>
    (integral_mono (P.retained_integrable μA μE hp hp' hm tx u stop n x D (fun _ => True))
      (P.retained_integrable μA μE hp hp' hm tx u j n x D (fun _ => True))
      (P.retained_le_earlier tx u stop j hstop n x D hD)).trans
        (P.same_tape_finite μA μE hp hp' hm tx ty u v last j hj n x y D hprev hdiff hc _
          hmatch hp8 hp38)))
  apply le_of_eq
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ P.eventualEvent tx u stop x (some (.chosen (u stop)))
  · rw [Set.indicator_of_mem hz]
    obtain ⟨_,H,obs,_,he⟩ := P.successTrace_witness tx u stop x z hz
    simp [f,successCalls,he,successReads,retained,tally_eq_sum]
  · simp [successTrace,hz,f,retained]

end Rules
end
end PaperMath.Transcript.Protocol
