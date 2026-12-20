module

public import PaperMath.Common.TranscriptSignature

/-! Joint measurability in the two private tapes and the common noise stream.
The assumptions concern one policy action at a fixed history. No completed
event or distribution of an execution is assumed measurable. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory
open scoped Classical

variable {ι β T A E Ω : Type*}

private instance countableAction [Countable ι] [Countable β] : Countable (AgentAction ι β) := by
  let code : AgentAction ι β → ι ⊕ Bool ⊕ β ⊕ Fin 3
    | .query i => .inl i
    | .sendBit b => .inr (.inl b)
    | .submit v => .inr (.inr (.inl v))
    | .takeExpertBit => .inr (.inr (.inr 0))
    | .abandon => .inr (.inr (.inr 1))
    | .stall => .inr (.inr (.inr 2))
  apply Function.Injective.countable (f := code)
  intro a b
  cases a <;> cases b <;> simp [code]

variable [MeasurableSpace Ω]

private theorem by_observation {D : Type*} [Countable D] (read : Ω → D)
    (hr : ∀ d, MeasurableSet {z | read z = d}) {S : Set Ω}
    (branches : ∀ d, ∃ V : Set Ω, MeasurableSet V ∧
      ∀ z, read z = d → (z ∈ S ↔ z ∈ V)) : MeasurableSet S := by
  choose V hV he using branches
  have h : S = ⋃ d, {z | read z = d} ∩ V d := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨read z, rfl, (he _ z rfl).mp hz⟩
    · rintro ⟨d, hd, hv⟩
      exact (he d z hd).mpr hv
  rw [h]
  exact MeasurableSet.iUnion fun d => (hr d).inter (hV d)

private theorem const_event (p : Prop) : MeasurableSet { _z : Ω | p } := by
  by_cases h : p <;> simp [h]

namespace Rules
variable [MeasurableSpace A] [MeasurableSpace E]

/-- The only measurability requirements on a protocol are the usual
single-action conditions at a fixed record and history. -/
structure MeasurablePolicy (P : Rules ι β T A E) : Prop where
  action : ∀ H priv d, MeasurableSet {a | P.agent a H priv = d}
  bit : ∀ t H b, MeasurableSet {e | P.expertBit t e H = b}
  abandon : ∀ t H b, MeasurableSet {e | P.expertAbandons t e H = b}

variable [Countable ι] [Countable β]

/-- The tape maps may themselves be coordinates of an arbitrary joint
probability space. Independence is not needed for this result. -/
theorem measurable_actualTrace_test (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (a : Ω → A) (e : Ω → E) (ha : Measurable a) (he : Measurable e)
    (t : T) (truth : ℕ → β) (target : ℕ) (world : ι → Bool)
    (test : Option (PrefixTrace ι β) → Prop) (n : ℕ) (H : History β) (priv : List (ι × Bool))
    (w : Ω → ℕ → ι → Bool) (hw : Measurable w) :
    MeasurableSet {z | test ((P.actualTrace (a z) t (e z) truth target n H priv).evaluate world (w z))} := by
  induction n generalizing H priv w with
  | zero => exact const_event (Ω := Ω) (test (some .pending))
  | succ n ih =>
    let key := fun z => (P.expertAbandons t (e z) H, P.agent (a z) H priv, P.expertBit t (e z) H)
    have hk : ∀ d, MeasurableSet {z | key z = d} := by
      rintro ⟨b, d, c⟩
      simp only [key, Prod.mk.injEq, Set.ofPred_and]
      exact ((hm.abandon t H b).preimage he).inter
        (((hm.action H priv d).preimage ha).inter ((hm.bit t H c).preimage he))
    apply by_observation key hk
    rintro ⟨b, d, c⟩
    simp only [key, Prod.mk.injEq]
    cases b
    case true =>
      refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
      rintro z ⟨hb, _, _⟩
      simp only [Set.mem_ofPred_eq, actualTrace, hb, ite_true, QueryTree.evaluate]
    case false =>
      cases d with
      | query i =>
        by_cases h : P.allowed H i = true
        · let tail := fun (z : Ω) k => w z (k+1)
          have htail : Measurable tail := by unfold tail; fun_prop
          let ans := fun z => Bool.xor (world i) (w z 0 i)
          have hans : Measurable ans :=
            (measurable_of_finite (fun b : Bool => Bool.xor (world i) b)).comp
              (show Measurable (fun z => w z 0 i) by fun_prop)
          refine ⟨{z | test ((P.actualTrace (a z) t (e z) truth target n H
            (priv ++ [(i,ans z)])).evaluate world (tail z))}, ?_, ?_⟩
          · apply by_observation ans (fun b => (measurableSet_singleton b).preimage hans)
            intro b
            refine ⟨_, ih H (priv ++ [(i,b)]) tail htail, ?_⟩
            intro z hz
            simp only [Set.mem_ofPred_eq, hz]
          · rintro z ⟨hb, hd, _⟩
            simp only [Set.mem_ofPred_eq, actualTrace, hb, hd, h, Bool.false_eq_true,
              ite_false, ite_true, QueryTree.evaluate, tail, ans]
        · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h, QueryTree.evaluate]
      | sendBit v =>
        by_cases h : P.parser H = .agent
        · refine ⟨_, ih (H ++ [.paid .agent v]) priv w hw, ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h]
        · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h, QueryTree.evaluate]
      | takeExpertBit =>
        by_cases h : P.parser H = .expert
        · refine ⟨_, ih (H ++ [.paid .expert c]) priv w hw, ?_⟩
          rintro z ⟨hb, hd, hc⟩
          simp [actualTrace, hb, hd, hc, h]
        · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h, QueryTree.evaluate]
      | submit v =>
        by_cases h : completed H = target
        · refine ⟨_, const_event (Ω := Ω) (test (some (.chosen v H priv))), ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h, QueryTree.evaluate]
        by_cases hv : v = truth (completed H)
        · refine ⟨_, ih (H ++ [.submitted v]) priv w hw, ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h, hv]
        · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
          rintro z ⟨hb, hd, _⟩
          simp [actualTrace, hb, hd, h, hv, QueryTree.evaluate]
      | abandon =>
        refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
        rintro z ⟨hb, hd, _⟩
        simp [actualTrace, hb, hd, QueryTree.evaluate]
      | stall =>
        refine ⟨_, const_event (Ω := Ω) (test (some .pending)), ?_⟩
        rintro z ⟨hb, hd, _⟩
        simp [actualTrace, hb, hd, QueryTree.evaluate]

theorem measurable_actual_test (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (a : Ω → A) (e : Ω → E) (ha : Measurable a) (he : Measurable e)
    (t : T) (truth : ℕ → β) (target : ℕ) (world : ι → Bool)
    (test : Option (PrefixAnswer β) → Prop) (n : ℕ) (H : History β) (priv : List (ι × Bool))
    (w : Ω → ℕ → ι → Bool) (hw : Measurable w) :
    MeasurableSet {z | test ((P.actual (a z) t (e z) truth target n H priv).evaluate world (w z))} := by
  have h := P.measurable_actualTrace_test hm a e ha he t truth target world
    (fun v => test (v.map PrefixTrace.erase)) n H priv w hw
  simp only [← QueryTree.evaluate_mapOutput, P.actualTrace_erase] at h
  exact h

theorem measurableSet_completedEvent (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (truth : ℕ → β) (target : ℕ) (world : ι → Bool)
    (out : Option (PrefixAnswer β)) (n : ℕ) :
    MeasurableSet (P.completedEvent t truth target world out n) :=
  P.measurable_actual_test (Ω := (A × E) × (ℕ → ι → Bool)) hm (fun z => z.1.1) (fun z => z.1.2)
    (by fun_prop) (by fun_prop) t truth target world (fun v => v = out) n [] [] Prod.snd measurable_snd

theorem measurableSet_eventualEvent (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (truth : ℕ → β) (target : ℕ) (world : ι → Bool)
    (out : Option (PrefixAnswer β)) :
    MeasurableSet (P.eventualEvent t truth target world out) := by
  rw [eventualEvent_eq_iUnion]
  exact MeasurableSet.iUnion (P.measurableSet_completedEvent hm t truth target world out)

theorem measurableSet_successWithSignature (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (truth : ℕ → β) (lastStage : ℕ) (world : ι → Bool) (s : List SignatureEvent) :
    MeasurableSet (P.successWithSignature t truth lastStage world s) := by
  let test := fun v : Option (PrefixTrace ι β) =>
    ∃ H obs, v = some (.chosen (truth lastStage) H obs) ∧
      signature (H ++ [.submitted (truth lastStage)]) = s
  have h : P.successWithSignature t truth lastStage world s =
      ⋃ n : ℕ, {z : (A × E) × (ℕ → ι → Bool) |
        test (P.finiteTrace z.1.1 t z.1.2 truth lastStage n z.2 world)} := by
    ext z
    simp only [successWithSignature, Set.mem_iUnion, Set.mem_ofPred_eq, test]
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    P.measurable_actualTrace_test (Ω := (A × E) × (ℕ → ι → Bool)) hm
      (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
      t truth lastStage world test n [] [] Prod.snd measurable_snd


omit [Countable ι] [Countable β] in
/-- Compatibility is determined on the expert tape alone. No conditioning
on survival or on the hidden queries of the agent is needed. -/
theorem measurableSet_compatible (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (t : T) (H script : History β) :
    MeasurableSet {e | P.Compatible t e H script} := by
  induction script generalizing H with
  | nil => simp [Compatible]
  | cons ev script ih =>
    cases ev with
    | submitted v => exact ih (H ++ [PublicEvent.submitted v])
    | paid who b =>
      cases who with
      | agent => exact ih (H ++ [PublicEvent.paid .agent b])
      | expert =>
        exact (hm.bit t H b).inter (ih (H ++ [PublicEvent.paid .expert b]))

/-- The forced script uses the same agent tape and response stream, without
access to any expert tape or true submission. -/
theorem measurable_forced_test (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (a : Ω → A) (ha : Measurable a) (world : ι → Bool)
    (test : Option (PrefixAnswer β) → Prop) (n : ℕ) (H script : History β)
    (priv : List (ι × Bool)) (w : Ω → ℕ → ι → Bool) (hw : Measurable w) :
    MeasurableSet {z | test ((P.forced (a z) n H script priv).evaluate world (w z))} := by
  induction n generalizing H script priv w with
  | zero => exact const_event (Ω := Ω) (test (some .pending))
  | succ n ih =>
    apply by_observation (fun z => P.agent (a z) H priv)
      (fun d => (hm.action H priv d).preimage ha)
    intro d
    cases d with
    | query i =>
      by_cases h : P.allowed H i = true
      · let tail := fun (z : Ω) k => w z (k+1)
        have htail : Measurable tail := by unfold tail; fun_prop
        let ans := fun z => Bool.xor (world i) (w z 0 i)
        have hans : Measurable ans :=
          (measurable_of_finite (fun b : Bool => Bool.xor (world i) b)).comp
            (show Measurable (fun z => w z 0 i) by fun_prop)
        refine ⟨{z | test ((P.forced (a z) n H script
          (priv ++ [(i,ans z)])).evaluate world (tail z))}, ?_, ?_⟩
        · apply by_observation ans (fun b => (measurableSet_singleton b).preimage hans)
          intro b
          refine ⟨_, ih H script (priv ++ [(i,b)]) tail htail, ?_⟩
          intro z hz
          simp only [Set.mem_ofPred_eq, hz]
        · intro z hd
          simp only [Set.mem_ofPred_eq, forced, hd, h, ite_true, QueryTree.evaluate, tail, ans]
      · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
        intro z hd
        simp [forced, hd, h, QueryTree.evaluate]
    | abandon =>
      refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
      intro z hd
      simp [forced, hd, QueryTree.evaluate]
    | stall =>
      refine ⟨_, const_event (Ω := Ω) (test (some .pending)), ?_⟩
      intro z hd
      simp [forced, hd, QueryTree.evaluate]
    | sendBit b =>
      match script with
      | .paid .agent c :: rest =>
        by_cases h : b = c
        · refine ⟨_, ih (H ++ [PublicEvent.paid .agent c]) rest priv w hw, ?_⟩
          intro z hd
          simp [forced, hd, h]
        · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
          intro z hd
          simp [forced, hd, h, QueryTree.evaluate]
      | [] | .submitted _ :: _ | .paid .expert _ :: _ =>
        refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
        intro z hd
        simp [forced, hd, QueryTree.evaluate]
    | takeExpertBit =>
      match script with
      | .paid .expert c :: rest =>
        refine ⟨_, ih (H ++ [PublicEvent.paid .expert c]) rest priv w hw, ?_⟩
        intro z hd
        simp [forced, hd]
      | [] | .submitted _ :: _ | .paid .agent _ :: _ =>
        refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
        intro z hd
        simp [forced, hd, QueryTree.evaluate]
    | submit b =>
      match script with
      | [] =>
        refine ⟨_, const_event (Ω := Ω) (test (some (.chosen b))), ?_⟩
        intro z hd
        simp [forced, hd, QueryTree.evaluate]
      | .submitted c :: rest =>
        by_cases h : b = c
        · refine ⟨_, ih (H ++ [PublicEvent.submitted c]) rest priv w hw, ?_⟩
          intro z hd
          simp [forced, hd, h]
        · refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
          intro z hd
          simp [forced, hd, h, QueryTree.evaluate]
      | .paid _ _ :: _ =>
        refine ⟨_, const_event (Ω := Ω) (test none), ?_⟩
        intro z hd
        simp [forced, hd, QueryTree.evaluate]

/-- Equality of expectations for every bounded statistic of the actual trace.
Its joint measurability follows from the single-action hypotheses alone. -/
theorem actualTrace_integral [Fintype ι] (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (t : T) (truth : ℕ → β) (target n : ℕ) (world : ι → Bool)
    (f : Option (PrefixTrace ι β) → ℝ) (hf : ∀ b, |f b| ≤ 1) :
    (∫ z, f (P.finiteTrace z.1.1 t z.1.2 truth target n z.2 world)
      ∂TranscriptNoise.masterLaw μA μE (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)) =
    ∫ ae, (P.actualTrace ae.1 t ae.2 truth target n [] []).expect p world
      (fun r => f ((P.actualTrace ae.1 t ae.2 truth target n [] []).answer r))
      ∂μA.prod μE := by
  have h := master_realization_integral_bounded μA μE hp hp' world
    (fun a e => P.actualTrace a t e truth target n [] []) (fun _ _ b => f b)
    (by
      simp only [QueryTree.realizeStream_eq_evaluate]
      intro S _
      exact P.measurable_actualTrace_test (Ω := (A × E) × (ℕ → ι → Bool)) hm
        (fun z => z.1.1) (fun z => z.1.2) (by fun_prop) (by fun_prop)
        t truth target world (fun v => f v ∈ S) n [] [] Prod.snd measurable_snd)
    (fun _ _ b => hf b)
  simpa only [QueryTree.realizeStream_eq_evaluate, finiteTrace] using h

/-- The corresponding exact expectation for the forced prefix, allowing any
fixed history and script, with no dependence on the expert's information. -/
theorem forced_integral [Fintype ι] (P : Rules ι β T A E) (hm : P.MeasurablePolicy)
    (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (n : ℕ) (H script : History β) (priv : List (ι × Bool))
    (f : Option (PrefixAnswer β) → ℝ) (hf : ∀ b, |f b| ≤ 1) :
    (∫ z, f ((P.forced z.1.1 n H script priv).evaluate world z.2)
      ∂TranscriptNoise.masterLaw μA μE (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)) =
    ∫ ae, (P.forced ae.1 n H script priv).expect p world
      (fun r => f ((P.forced ae.1 n H script priv).answer r))
      ∂μA.prod μE := by
  have h := master_realization_integral_bounded μA μE hp hp' world
    (fun a _ => P.forced a n H script priv) (fun _ _ b => f b)
    (by
      simp only [QueryTree.realizeStream_eq_evaluate]
      intro S _
      exact P.measurable_forced_test (Ω := (A × E) × (ℕ → ι → Bool)) hm
        (fun z => z.1.1) (by fun_prop) world (fun v => f v ∈ S)
        n H script priv Prod.snd measurable_snd)
    (fun _ _ b => hf b)
  simpa only [QueryTree.realizeStream_eq_evaluate] using h

end Rules
end
end PaperMath.Transcript.Protocol
