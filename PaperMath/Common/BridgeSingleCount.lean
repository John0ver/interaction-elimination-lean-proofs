module

public import PaperMath.Common.BridgeSingleEvents

/-! H.15. The number of observations on the selected event is measurable and agrees with the count at every finite witness of that event. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (v : Point A E ι m) (x : Word ι)

abbrev A₀ := emits X v x (target X v x)
abbrev Aₖ (k : ℕ) := part X v x (target X v x) k

def acceptedCount : Result ι → ℕ
  | some (.chosen a _ o) => if a = target X v x then tally (X.blockMask v.2.1) o else 0
  | _ => 0

def amountAt (k : ℕ) (w : Noise ι) := acceptedCount X v x (cut X v x k w)

def N (w : Noise ι) := ⨆ k, amountAt X v x k w

theorem amount_measurable (k : ℕ) : Measurable (amountAt X v x k) := by
  intro s _
  exact X.P.measurable_actualTrace_test (Ω := Noise ι) X.measurable
    (fun _ => v.1.1.1) (fun _ => v.1.1.2) measurable_const measurable_const
    (X.M.mulVec x) (X.answer x) v.2.1.val (observedBits x)
    (fun r => acceptedCount X v x r ∈ s) k (q X v).1 (q X v).2 id measurable_id

theorem N_measurable : Measurable (N X v x) :=
  Measurable.iSup (amount_measurable X v x)

theorem amount_zero {k : ℕ} {w : Noise ι} (hw : w ∉ Aₖ X v x k) :
    amountAt X v x k w = 0 := by
  unfold amountAt
  cases h : cut X v x k w with
  | none => rfl
  | some r =>
    cases r with
    | pending => rfl
    | chosen a K o =>
      have hn : a ≠ target X v x := by intro he; exact hw ⟨K,o,by rwa [← he]⟩
      simp [acceptedCount,hn]

theorem N_eq {k : ℕ} {w : Noise ι} {K : Public ι} {o : Reads ι}
    (h : cut X v x k w = some (.chosen (target X v x) K o)) :
    N X v x w = tally (X.blockMask v.2.1) o := by
  have hu (l) : amountAt X v x l w ≤ tally (X.blockMask v.2.1) o := by
    by_cases hw : w ∈ Aₖ X v x l
    · obtain ⟨K',o',h'⟩ := hw
      have ho := (unique_reads X v x _ h h').2
      simp [amountAt,h',acceptedCount,ho]
    · rw [amount_zero X v x hw]
      exact Nat.zero_le _
  refine le_antisymm (ciSup_le hu) ?_
  have hh := le_ciSup (f := fun l => amountAt X v x l w)
    (show BddAbove (Set.range fun l => amountAt X v x l w) from
      ⟨_,by rintro _ ⟨l,rfl⟩; exact hu l⟩) k
  exact le_trans (by simp [amountAt,h,acceptedCount]) hh

theorem amount_eq (k : ℕ) (w : Noise ι) :
    amountAt X v x k w = (Aₖ X v x k).indicator (N X v x) w := by
  by_cases hw : w ∈ Aₖ X v x k
  · rw [Set.indicator_of_mem hw]
    obtain ⟨K,o,he⟩ := hw
    rw [N_eq X v x he]
    simp [amountAt,he,acceptedCount]
  · rw [Set.indicator_of_notMem hw,amount_zero X v x hw]
end Single

end
end PaperMath.Bridge
