module

public import PaperMath.Common.TranscriptIntermediate
public import PaperMath.Common.TranscriptMeasurability

/-! A successful stopped trace is the unique finite record witnessed on a
single realization. It contains every paid event and every actual response. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory Filter
open scoped Classical Topology
variable {ι β T A E : Type*}

abbrev Sample (A E ι : Type*) := (A × E) × (ℕ → ι → Bool)

namespace Rules

theorem chosen_stable (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (u : ℕ → β) (j n m : ℕ) (hnm : n ≤ m) (H : History β) (priv : List (ι × Bool))
    (w : ℕ → ι → Bool) (x : ι → Bool) (b : β) (H' : History β) (obs : List (ι × Bool))
    (he : (P.actualTrace a t e u j n H priv).evaluate x w = some (.chosen b H' obs)) :
    (P.actualTrace a t e u j m H priv).evaluate x w = some (.chosen b H' obs) := by
  induction n generalizing m H priv w with
  | zero => simp [actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h := Nat.le_of_succ_le_succ hnm
      rw [actualTrace] at he ⊢
      split at he
      · contradiction
      rename_i ha
      rw [ite_eq_right ha]
      cases hd : P.agent a H priv with
      | query i =>
        simp only [hd] at he
        dsimp only
        split at he
        · rename_i hi
          rw [ite_eq_left hi, QueryTree.evaluate]
          rw [QueryTree.evaluate] at he
          exact ih m h _ _ _ he
        · contradiction
      | sendBit v | takeExpertBit =>
        simp only [hd] at he
        dsimp only
        split at he
        · rename_i hi
          rw [ite_eq_left hi]
          exact ih m h _ _ _ he
        · contradiction
      | submit v =>
        simp only [hd] at he
        dsimp only
        split at he
        · rename_i hj
          rw [ite_eq_left hj]
          exact he
        · rename_i hj
          rw [ite_eq_right hj]
          split at he
          · rename_i hv
            rw [ite_eq_left hv]
            exact ih m h _ _ _ he
          · contradiction
      | abandon | stall => simp [hd,QueryTree.evaluate] at he

/-- The original trace at the first finite witness of a correct complete
submission. Non-success has no retained trace. -/
def successTrace (P : Rules ι β T A E) (t : T) (u : ℕ → β) (j : ℕ)
    (x : ι → Bool) (z : Sample A E ι) : Option (PrefixTrace ι β) :=
  if z ∈ P.eventualEvent t u j x (some (.chosen (u j))) then
    P.finiteTrace z.1.1 t z.1.2 u j (P.completionBudget t u j x (some (.chosen (u j))) z) z.2 x
  else none

theorem successTrace_witness (P : Rules ι β T A E) (t : T) (u : ℕ → β) (j : ℕ)
    (x : ι → Bool) (z : Sample A E ι)
    (hz : z ∈ P.eventualEvent t u j x (some (.chosen (u j)))) :
    ∃ n H obs, P.finiteTrace z.1.1 t z.1.2 u j n z.2 x = some (.chosen (u j) H obs) ∧
      P.successTrace t u j x z = some (.chosen (u j) H obs) := by
  rw [successTrace, ite_eq_left hz]
  let n := P.completionBudget t u j x (some (.chosen (u j))) z
  have h : P.finiteOutcome z.1.1 t z.1.2 u j n z.2 x = some (.chosen (u j)) := by
    change ∃ k, P.finiteOutcome z.1.1 t z.1.2 u j k z.2 x = some (.chosen (u j)) at hz
    unfold n completionBudget
    rw [dite_eq_left hz]
    exact Nat.find_spec hz
  rw [← P.finiteTrace_erase, Option.map_eq_some_iff] at h
  obtain ⟨v,hv,hb⟩ := h
  cases v with
  | pending => contradiction
  | chosen b H obs =>
    cases hb
    exact ⟨n,H,obs,hv,hv⟩

theorem successTrace_eq (P : Rules ι β T A E) (t : T) (u : ℕ → β) (j : ℕ)
    (x : ι → Bool) (z : Sample A E ι) (n : ℕ) (H : History β) (obs : List (ι × Bool))
    (he : P.finiteTrace z.1.1 t z.1.2 u j n z.2 x = some (.chosen (u j) H obs)) :
    P.successTrace t u j x z = some (.chosen (u j) H obs) := by
  have hz : z ∈ P.eventualEvent t u j x (some (.chosen (u j))) := by
    refine ⟨n,?_⟩
    rw [← P.finiteTrace_erase, he]
    rfl
  obtain ⟨m,H',obs',hm,ht⟩ := P.successTrace_witness t u j x z hz
  have h1 := P.chosen_stable z.1.1 t z.1.2 u j m (max n m) (le_max_right _ _) [] []
    z.2 x _ H' obs' hm
  have h2 := P.chosen_stable z.1.1 t z.1.2 u j n (max n m) (le_max_left _ _) [] []
    z.2 x _ H obs he
  exact ht.trans (h1.symm.trans h2)

theorem successTrace_iff (P : Rules ι β T A E) (t : T) (u : ℕ → β) (j : ℕ)
    (x : ι → Bool) (z : Sample A E ι) (H : History β) (obs : List (ι × Bool)) :
    P.successTrace t u j x z = some (.chosen (u j) H obs) ↔
      ∃ n, P.finiteTrace z.1.1 t z.1.2 u j n z.2 x = some (.chosen (u j) H obs) := by
  constructor
  · intro h
    rw [successTrace] at h
    split at h
    · exact ⟨_,h⟩
    · contradiction
  · rintro ⟨n,hn⟩
    exact P.successTrace_eq t u j x z n H obs hn

theorem successWithSignature_iff (P : Rules ι β T A E) (t : T) (u : ℕ → β) (j : ℕ)
    (x : ι → Bool) (z : Sample A E ι) (s : List SignatureEvent) :
    z ∈ P.successWithSignature t u j x s ↔
      ∃ H obs, P.successTrace t u j x z = some (.chosen (u j) H obs) ∧
        signature (H ++ [.submitted (u j)]) = s := by
  constructor
  · rintro ⟨n,H,obs,he,hs⟩
    exact ⟨H,obs,P.successTrace_eq t u j x z n H obs he,hs⟩
  · rintro ⟨H,obs,he,hs⟩
    obtain ⟨n,hn⟩ := (P.successTrace_iff t u j x z H obs).mp he
    exact ⟨n,H,obs,hn,hs⟩

variable [Countable ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]

theorem measurable_successTrace_test (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (u : ℕ → β) (j : ℕ) (x : ι → Bool) (test : Option (PrefixTrace ι β) → Prop) :
    MeasurableSet {z | test (P.successTrace t u j x z)} := by
  let S := P.eventualEvent t u j x (some (.chosen (u j)))
  let f := fun v : Option (PrefixTrace ι β) =>
    ∃ H obs, v = some (.chosen (u j) H obs) ∧ test v
  let V (n : ℕ) := {z : Sample A E ι | f (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)}
  have hmV : ∀ n, MeasurableSet (V n) := fun n =>
    P.measurable_actualTrace_test (Ω := Sample A E ι) hm
      (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
      t u j x f n [] [] Prod.snd measurable_snd
  have h : {z | test (P.successTrace t u j x z)} =
      (Sᶜ ∩ {_z | test none}) ∪ ⋃ n, V n := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_iUnion,
      Set.mem_compl_iff,V,f]
    constructor
    · intro ht
      by_cases hz : z ∈ S
      · obtain ⟨n,H,obs,he,hs⟩ := P.successTrace_witness t u j x z hz
        exact Or.inr ⟨n,H,obs,he,by rwa [he,← hs]⟩
      · exact Or.inl ⟨hz,by rw [successTrace,ite_eq_right hz] at ht; exact ht⟩
    · rintro (⟨hz,ht⟩ | ⟨n,H,obs,he,ht⟩)
      · rwa [successTrace,ite_eq_right hz]
      · rwa [P.successTrace_eq t u j x z n H obs he,← he]
  rw [h]
  exact ((P.measurableSet_eventualEvent hm t u j x _).compl.inter
    (by by_cases hn : test none <;> simp [hn])).union (MeasurableSet.iUnion hmV)

omit [Countable ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E] in
/-- A statistic supported by successful traces is eventually constant on
every realization, even when the protocol has no uniform stopping bound. -/
theorem successful_statistic_stable (P : Rules ι β T A E) (t : T)
    (u : ℕ → β) (j : ℕ) (x : ι → Bool) (f : Option (PrefixTrace ι β) → ℝ)
    (hf : ∀ v, (∀ H obs, v ≠ some (.chosen (u j) H obs)) → f v = 0)
    (z : Sample A E ι) :
    ∀ᶠ n in atTop, f (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x) = f (P.successTrace t u j x z) := by
  by_cases hz : z ∈ P.eventualEvent t u j x (some (.chosen (u j)))
  · obtain ⟨m,H,obs,hm,hs⟩ := P.successTrace_witness t u j x z hz
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hs]
    exact congrArg f (P.chosen_stable z.1.1 t z.1.2 u j m n hn [] [] z.2 x _ H obs hm)
  · rw [successTrace,ite_eq_right hz,hf none (by simp)]
    exact Eventually.of_forall fun n => hf _ fun H obs he => hz (by
      refine ⟨n,?_⟩
      rw [← P.finiteTrace_erase,he]
      rfl)

/-- Passage to the unbounded event for bounded successful statistics. -/
theorem success_integral_limit (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (μ : Measure (Sample A E ι)) [IsFiniteMeasure μ]
    (t : T) (u : ℕ → β) (j : ℕ) (x : ι → Bool) (f : Option (PrefixTrace ι β) → ℝ)
    (hf : ∀ v, (∀ H obs, v ≠ some (.chosen (u j) H obs)) → f v = 0)
    (hb : ∀ v, |f v| ≤ 1) :
    Tendsto (fun n => ∫ z, f (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x) ∂μ)
      atTop (𝓝 (∫ z, f (P.successTrace t u j x z) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    apply Measurable.aestronglyMeasurable
    intro S _
    exact P.measurable_actualTrace_test (Ω := Sample A E ι) hm
      (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
      t u j x (fun v => f v ∈ S) n [] [] Prod.snd measurable_snd
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hb (P.finiteTrace z.1.1 t z.1.2 u j n z.2 x)
  · exact Eventually.of_forall fun z =>
      tendsto_const_nhds.congr' ((P.successful_statistic_stable t u j x f hf z).mono
        (fun _ h => h.symm))

end Rules
end
end PaperMath.Transcript.Protocol
