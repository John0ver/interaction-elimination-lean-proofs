module

public import PaperMath.Common.BridgeReportChronology

/-! Measurability of each finite chronological word for arbitrary independent tape distributions. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x : Word ι) (j n : ℕ) (H : Public ι) (o : Reads ι)

theorem log_measurable (f : List Bool → ℝ) :
    Measurable (fun z : Sample A E ι => f (logWord X z.1 x j n H o z.2)) := by
  have : Countable (AgentAction ι (BlockAnswer ι)) := countable_action
  induction n generalizing H o f with
  | zero => simp only [logWord]; exact measurable_const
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
      refine ⟨fun _ => f [],measurable_const,?_⟩
      rintro z ⟨hb,_,_⟩
      simp [logWord,hb]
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
          refine ⟨fun z => f (bit z :: logWord X (shift z).1 x j n H (o ++ [(i,bit z)]) (shift z).2),?_,?_⟩
          · apply choose_measurable (r := bit)
              (fun d => (measurableSet_singleton d).preimage hbit)
            intro d
            refine ⟨_,(ih H (o ++ [(i,d)]) (fun s => f (d::s))).comp hshift,?_⟩
            intro z hz
            simp only [hz,Function.comp_apply]
          rintro z ⟨hb,ha,_⟩
          simp [logWord,hb,ha,hi,shift,bit]
        · refine ⟨fun _ => f [],measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [logWord,hb,ha,hi]
      | sendBit d =>
        by_cases hi : X.P.parser H = .agent
        · refine ⟨_,ih (H ++ [.paid .agent d]) o (fun s => f (d::s)),?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [logWord,hb,ha,hi]
        · refine ⟨fun _ => f [],measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [logWord,hb,ha,hi]
      | takeExpertBit =>
        by_cases hi : X.P.parser H = .expert
        · refine ⟨_,ih (H ++ [.paid .expert c]) o (fun s => f (c::s)),?_⟩
          rintro z ⟨hb,ha,hc⟩
          simp [logWord,hb,ha,hc,hi]
        · refine ⟨fun _ => f [],measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp [logWord,hb,ha,hi]
      | submit d =>
        by_cases hi : completed H = j ∨ d ≠ X.answer x (completed H)
        · refine ⟨fun _ => f [],measurable_const,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp only [logWord,hb,ha,hi,Bool.false_eq_true,↓reduceIte]
        · refine ⟨_,ih (H ++ [.submitted d]) o f,?_⟩
          rintro z ⟨hb,ha,_⟩
          simp only [logWord,hb,ha,hi,Bool.false_eq_true,↓reduceIte]
      | abandon =>
        refine ⟨fun _ => f [],measurable_const,?_⟩
        rintro z ⟨hb,ha,_⟩
        simp [logWord,hb,ha]
      | stall =>
        refine ⟨fun _ => f [],measurable_const,?_⟩
        rintro z ⟨hb,ha,_⟩
        simp [logWord,hb,ha]

theorem log_fiber (B : List Bool) :
    MeasurableSet {z : Sample A E ι | logWord X z.1 x j n H o z.2 = B} := by
  have h := log_measurable X x j n H o (fun u => if u = B then 1 else 0)
  simpa [Set.preimage] using h (measurableSet_singleton (1:ℝ))

end Report

end
end PaperMath.Bridge
