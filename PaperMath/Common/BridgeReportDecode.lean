module

public import PaperMath.Common.BridgeReportDiary

/-! The estimator of H.5 depends measurably on the agent tape and the chronological word only. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

theorem replay_test (j n : ℕ) (H : Public ι) (o : Reads ι) (B : List Bool)
    (f : Option (BlockAnswer ι) → ℝ) :
    Measurable (fun a => f (X.P.replay a j n H o B)) := by
  have : Countable (AgentAction ι (BlockAnswer ι)) := countable_action
  induction n generalizing H o B with
  | zero => simp only [Rules.replay]; exact measurable_const
  | succ n ih =>
    apply choose_measurable (r := fun a => X.P.agent a H o) (X.measurable.action H o)
    intro d
    cases d with
    | query i =>
      cases B with
      | nil =>
        refine ⟨fun _ => f none,measurable_const,?_⟩
        intro a ha; simp [Rules.replay,ha]
      | cons b B =>
        refine ⟨_,ih H (o ++ [(i,b)]) B,?_⟩
        intro a ha; simp [Rules.replay,ha]
    | sendBit b =>
      refine ⟨_,ih (H ++ [.paid .agent b]) o B.tail,?_⟩
      intro a ha; simp [Rules.replay,ha]
    | takeExpertBit =>
      cases B with
      | nil =>
        refine ⟨fun _ => f none,measurable_const,?_⟩
        intro a ha; simp [Rules.replay,ha]
      | cons b B =>
        refine ⟨_,ih (H ++ [.paid .expert b]) o B,?_⟩
        intro a ha; simp [Rules.replay,ha]
    | submit b =>
      by_cases h : completed H = j
      · refine ⟨fun _ => f (some b),measurable_const,?_⟩
        intro a ha; simp [Rules.replay,ha,h]
      · refine ⟨_,ih (H ++ [.submitted b]) o B,?_⟩
        intro a ha; simp [Rules.replay,ha,h]
    | abandon | stall =>
      refine ⟨fun _ => f none,measurable_const,?_⟩
      intro a ha; simp [Rules.replay,ha]

variable (a : A) (B : List Bool) (x : Word ι)

def consistent :=
  ∀ᶠ n in atTop, ∀ j : Fin m, X.P.replay a j.val n [] [] B = some (X.answer x j.val)

theorem unique (y : Word ι) (hx : consistent X a B x) (hy : consistent X a B y) : x = y := by
  obtain ⟨n,hn,hn'⟩ := (Eventually.and hx hy).exists
  funext i
  exact (blockAnswer_eq_iff X.stage X.u x y (X.stage i).val).mp
    (Option.some.inj ((hn _).symm.trans (hn' _))) i rfl

theorem consistent_measurable : MeasurableSet {a | consistent X a B x} := by
  have he : {a | consistent X a B x} =
      ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), ⋂ j : Fin m,
        {a | X.P.replay a j.val n [] [] B = some (X.answer x j.val)} := by
    ext a
    simp only [consistent,Set.mem_ofPred_eq,eventually_atTop,Set.mem_iUnion,Set.mem_iInter]
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro j
  have h := replay_test X j.val n [] [] B (fun r => if r = some (X.answer x j.val) then 1 else 0)
  simpa [Set.preimage] using h (measurableSet_singleton (1:ℝ))

def candidate : Option (Word ι) :=
  if h : ∃ y, consistent X a B y then some h.choose else none

theorem candidate_some : candidate X a B = some x ↔ consistent X a B x := by
  rw [candidate]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun hx => unique X a B _ _ h.choose_spec hx⟩
  · rename_i h
    exact ⟨by simp,fun hx => (h ⟨_,hx⟩).elim⟩

theorem candidate_measurable (u : Option (Word ι)) :
    MeasurableSet {a | candidate X a B = u} := by
  cases u with
  | some y => simp only [candidate_some]; exact consistent_measurable X B y
  | none =>
    have h : {a | candidate X a B = none} = (⋃ y, {a | consistent X a B y})ᶜ := by
      ext z
      simp [candidate]
    rw [h]
    exact (MeasurableSet.iUnion (consistent_measurable X B)).compl

end Report

end
end PaperMath.Bridge
