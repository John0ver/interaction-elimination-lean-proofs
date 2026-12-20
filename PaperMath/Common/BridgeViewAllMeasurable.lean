module

public import PaperMath.Common.BridgeViewAllStops

/-! Joint measurability of the stopped stage payoff on both tapes and the original infinite noise sequence. -/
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

namespace EndView

omit [Fintype ι] in
theorem countable_action [Countable ι] [Countable β] : Countable (AgentAction ι β) := by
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

variable (x : Word ι) (j n : ℕ) (H : Public ι) (o : Reads ι)

theorem stopped_measurable (f : Option (State ι) → ℝ) :
    Measurable (fun z : Sample A E ι => f (stopped X z.1 x j n H o z.2)) := by
  have : Countable (AgentAction ι (BlockAnswer ι)) := countable_action
  induction n generalizing H o with
  | zero => simp only [stopped,Path.stop]; exact measurable_const
  | succ n ih =>
    let key (z : Sample A E ι) := (X.P.expertAbandons (X.M.mulVec x) z.1.2 H,
      X.P.agent z.1.1 H o,X.P.expertBit (X.M.mulVec x) z.1.2 H)
    have hk (r) : MeasurableSet {z | key z = r} := by
      rcases r with ⟨b,d,c⟩
      simp only [key,Prod.mk.injEq,Set.ofPred_and]
      exact ((X.measurable.abandon _ H b).preimage (by fun_prop)).inter
        (((X.measurable.action H o d).preimage (by fun_prop)).inter
          ((X.measurable.bit _ H c).preimage (by fun_prop)))
    apply choose_measurable hk
    rintro ⟨b,d,c⟩
    simp only [key,Prod.mk.injEq]
    cases b with
    | true =>
      refine ⟨fun _ => f (some (H,o)),measurable_const,?_⟩
      rintro z ⟨hb,_,_⟩
      simp [stopped,Path.stop,hb]
    | false =>
      cases d with
      | query i =>
        by_cases hi : X.P.allowed H i = true
        · let shift (z : Sample A E ι) : Sample A E ι := (z.1,fun l => z.2 (l+1))
          let bit (z : Sample A E ι) := Bool.xor (observedBits x i) (z.2 0 i)
          have hshift : Measurable shift := by unfold shift; fun_prop
          have hbit : Measurable bit :=
            (measurable_of_finite (fun d : Bool => Bool.xor (observedBits x i) d)).comp
              (show Measurable (fun z : Sample A E ι => z.2 0 i) by fun_prop)
          refine ⟨fun z => f (stopped X (shift z).1 x j n H (o ++ [(i,bit z)]) (shift z).2),?_,?_⟩
          · apply choose_measurable (r := bit)
              (fun d => (measurableSet_singleton d).preimage hbit)
            intro d
            refine ⟨_,(ih H (o ++ [(i,d)])).comp hshift,?_⟩
            intro z hz
            simp only [hz,Function.comp_apply]
          rintro z ⟨hb,ha,_⟩
          simp [stopped,Path.stop,hb,ha,hi,shift,bit]
        · refine ⟨fun _ => f none,measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [stopped,Path.stop,hb,ha,hi]
      | sendBit d =>
        by_cases hi : X.P.parser H = .agent
        · refine ⟨_,ih (H ++ [.paid .agent d]) o,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [stopped,Path.stop,hb,ha,hi]
        · refine ⟨fun _ => f none,measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [stopped,Path.stop,hb,ha,hi]
      | takeExpertBit =>
        by_cases hi : X.P.parser H = .expert
        · refine ⟨_,ih (H ++ [.paid .expert c]) o,?_⟩
          rintro z ⟨hb,ha,hc⟩
          simp [stopped,Path.stop,hb,ha,hc,hi]
        · refine ⟨fun _ => f none,measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [stopped,Path.stop,hb,ha,hi]
      | submit d =>
        by_cases hi : completed H = j ∨ d ≠ X.answer x (completed H)
        · refine ⟨fun _ => f (some (H,o)),measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp only [stopped,Path.stop,hb,ha,hi,Bool.false_eq_true,↓reduceIte]
        · refine ⟨_,ih (H ++ [.submitted d]) o,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp only [stopped,Path.stop,hb,ha,hi,Bool.false_eq_true,↓reduceIte]
      | abandon =>
        refine ⟨fun _ => f (some (H,o)),measurable_const,?_⟩
        rintro z ⟨hb,ha,_⟩
        simp [stopped,Path.stop,hb,ha]
      | stall =>
        refine ⟨fun _ => f none,measurable_const,?_⟩
        rintro z ⟨hb,ha,_⟩
        simp [stopped,Path.stop,hb,ha]

theorem avg_measurable (g : State ι → ℝ) : Measurable (fun t => avg X t x j n H o g) := by
  simp only [avg_eq]
  exact ((stopped_measurable X x j n H o (test j g)).stronglyMeasurable.integral_prod_right'
    (ν := X.noise)).measurable

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
