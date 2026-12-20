module

public import PaperMath.Common.BridgeReportReplay
public import PaperMath.Common.BridgeReportLogMeasure

/-! The actual binary word as a measurable eventual value, with length equality and reconstruction on success. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

section Selection

variable {Ω U : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → U) (u₀ : U)

def settles (z : Ω) (u : U) := ∀ᶠ n in atTop, f n z = u

def pick (z : Ω) := if h : ∃ u, settles f z u then h.choose else u₀

omit [MeasurableSpace Ω] in
theorem pick_eq (z : Ω) (u : U) (h : settles f z u) : pick f u₀ z = u := by
  have e : ∃ v, settles f z v := ⟨u,h⟩
  obtain ⟨n,hn,hv⟩ := (Eventually.and e.choose_spec h).exists
  rw [pick,dite_eq_left e]
  exact hn.symm.trans hv

variable (hf : ∀ n u, MeasurableSet {z | f n z = u})
include hf in
theorem settles_measurable (u : U) : MeasurableSet {z | settles f z u} := by
  have he : {z | settles f z u} = ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), {z | f n z = u} := by
    ext z
    simp only [settles,Set.mem_ofPred_eq,eventually_atTop,Set.mem_iUnion,Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => hf n u

include hf in
theorem pick_measurable [Countable U] (u : U) : MeasurableSet {z | pick f u₀ z = u} := by
  have h : {z | pick f u₀ z = u} =
      {z | settles f z u} ∪ (⋃ v, {z | settles f z v})ᶜ ∩ { _z | u₀ = u} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_iUnion]
    by_cases he : ∃ v, settles f z v
    · obtain ⟨v,hv⟩ := he
      have hx : ∃ v, settles f z v := ⟨v,hv⟩
      simp only [hx,not_true_eq_false,false_and,or_false]
      exact ⟨fun hp => (pick_eq f u₀ z v hv).symm.trans hp ▸ hv, pick_eq f u₀ z u⟩
    · simp [pick,he,show ¬ settles f z u from fun h => he ⟨_,h⟩]
  rw [h]
  refine (settles_measurable f hf _).union
    ((MeasurableSet.iUnion (settles_measurable f hf)).compl.inter ?_)
  by_cases he : u₀ = u <;> simp [he]

end Selection

variable (x : Word ι)

def diary := pick (fun n (z : Sample A E ι) => logWord X z.1 x (m-1) n [] [] z.2) []

theorem diary_measurable (B : List Bool) : MeasurableSet {z | diary X x z = B} :=
  pick_measurable _ _ (fun n b => log_fiber X x (m-1) n [] [] b) B

theorem diary_eq (z : Sample A E ι) (n : ℕ) {K : Public ι} {o : Reads ι}
    (h : stopped X z.1 x (m-1) n [] [] z.2 = some (K,o)) :
    diary X x z = logWord X z.1 x (m-1) n [] [] z.2 :=
  pick_eq _ _ _ _ (eventually_atTop.mpr
    ⟨n,(length_and_stable X z.1 x (m-1) n [] [] z.2 h).2⟩)

theorem diary_length (C : X.Ledger) (hend : terminates X C) :
    ∀ᵐ z ∂X.μ, ((diary X x z).length:ℝ) = C.count x z := by
  filter_upwards [hend x] with z hz
  obtain ⟨K,hK,n,hn⟩ := hz
  have h := (length_and_stable X z.1 x (m-1) n [] [] z.2 hn).1
  rw [diary_eq X x z n hn,C.count_eq,← hK]
  simp only [show paidLength ([] : Public ι) = 0 from rfl,List.length_nil,zero_add] at h
  exact congrArg Nat.cast h

theorem diary_replay (z : Sample A E ι) (h : z ∈ X.G x (m-1)) :
    ∀ᶠ n in atTop, ∀ j : Fin m,
      X.P.replay z.1.1 j.val n [] [] (diary X x z) = some (X.answer x j.val) := by
  obtain ⟨n,K,o,he,_⟩ := X.P.successTrace_witness _ _ _ _ z h
  have hs : stopped X z.1 x (m-1) n [] [] z.2 = some (K,o) :=
    Path.stops_of_submission _ _ _ _ _ _ _ _ _ _ _ _ he le_rfl (Nat.zero_le _) (fun _ => rfl)
  rw [diary_eq X x z n hs]
  filter_upwards [eventually_ge_atTop n] with l hl
  intro j
  exact replay_log X z.1 x (m-1) n [] [] z.2 K o (Nat.zero_le _) he l hl j.val
    (Nat.zero_le _) (by omega)

end Report

end
end PaperMath.Bridge
