module

public import PaperMath.Common.BridgeViewEntropy

/-! Characterize every opening by the preceding actual submission. Charge the successful transcript against the real ledger. -/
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

variable (z : Sample A E ι) (x : Word ι)

theorem next_iff (j : ℕ) (q : State ι) :
    arrival X z x (j+1) = some q ↔ ∃ k H o,
      X.tr k z x j = some (.chosen (X.answer x j) H o) ∧
      q = (H ++ [.submitted (X.answer x j)],o) := by
  constructor
  · intro h
    by_cases he : z ∈ X.G x j
    · obtain ⟨k,H,o,hk,hv⟩ := X.P.successTrace_witness _ _ _ _ z he
      rw [arrival,hv] at h
      exact ⟨k,H,o,hk,(Option.some.inj h).symm⟩
    · rw [arrival,Rules.successTrace,ite_eq_right he] at h
      contradiction
  · rintro ⟨k,H,o,hk,rfl⟩
    rw [arrival,X.P.successTrace_eq _ _ _ _ z k H o hk]

theorem arrives_iff (j : ℕ) :
    (arrival X z x (j+1)).isSome = true ↔ z ∈ X.G x j := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨k,H,o,he,_⟩ := (next_iff X z x j q).mp hq
    refine ⟨k,?_⟩
    rw [← X.P.finiteTrace_erase]
    change (X.tr k z x j).map _ = _
    rw [he]; rfl
  · intro he
    obtain ⟨k,H,o,hk,_⟩ := X.P.successTrace_witness _ _ _ _ z he
    exact ⟨_,(next_iff X z x j _).mpr ⟨k,H,o,hk,rfl⟩⟩

theorem completed_entry (j : ℕ) {q : State ι} (h : arrival X z x j = some q) :
    completed q.1 = j := by
  cases j with
  | zero =>
    simp only [arrival,Option.some.injEq] at h
    subst q; rfl
  | succ j =>
    obtain ⟨k,H,o,hk,rfl⟩ := (next_iff X z x j _).mp h
    simpa only [completed_submitted] using congrArg Nat.succ
      (X.P.chosen_completed _ _ _ _ _ _ _ _ _ _ hk)

theorem arrival_measurable (j : ℕ) (t : Option (State ι) → Prop) :
    MeasurableSet {v | t (arrival X v x j)} := by
  cases j with
  | zero =>
    by_cases h : t (some ([],[])) <;> simp [arrival,h]
  | succ j =>
    let f : Option (PrefixTrace ι (BlockAnswer ι)) → Option (State ι)
      | some (.chosen v H o) => some (H ++ [.submitted v],o)
      | _ => none
    exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x) j
      (observedBits x) (fun r => t (f r))

theorem raw_measurable (t : List Bool → Prop) :
    MeasurableSet {v | t (raw X v x)} := by
  let f : Option (PrefixTrace ι (BlockAnswer ι)) → List Bool
    | some (.chosen _ H _) => paidWord H
    | _ => []
  exact X.P.measurable_successTrace_test X.measurable (X.M.mulVec x) (X.answer x) (m-1)
    (observedBits x) (fun r => t (f r))

theorem word_le (C : X.Ledger) :
    ∀ᵐ v ∂X.μ, (raw X v x).length ≤ C.paid x v := by
  filter_upwards [C.records x] with v hv
  by_cases hs : v ∈ X.G x (m-1)
  · obtain ⟨k,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ v hs
    rw [raw,ht]
    exact (paid_length H).le.trans ((hv _ le_rfl k H o he).2 rfl).2.le
  · rw [raw,Rules.successTrace,ite_eq_right hs]
    exact Nat.zero_le _

end Opening
end ViewTest

end
end PaperMath.Bridge
