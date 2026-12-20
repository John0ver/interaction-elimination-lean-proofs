module

public import PaperMath.Common.UninformedTransfer

/-! H.10–H.11. A one-participant transducer with private memory and a
pair of independent random tapes. Its only outward actions are a query
or a complete submission. A virtual bit is a private memory update. -/
@[expose] public section
namespace PaperMath.Solo
noncomputable section
open Transcript Transcript.Protocol MeasureTheory
open scoped Classical
variable {ι β A E T : Type*}

inductive Step (ι β : Type*) where
  | ask (i : ι)
  | remember (side : Speaker) (bit : Bool)
  | submit (b : β)
  | abandon
  | stall

abbrev Agent (ι β Z : Type*) := Z → History β → List (ι × Bool) → Step ι β

def run {Z : Type*} (D : Agent ι β Z) (z : Z) (u : ℕ → β) (j : ℕ) :
    ℕ → History β → List (ι × Bool) → QueryTree ι (PrefixTrace ι β)
  | 0,_,_ => .terminal (some .pending)
  | n+1,H,o =>
    match D z H o with
    | .ask i => .query i (fun b => run D z u j n H (o ++ [(i,b)]))
    | .remember side bit => run D z u j n (H ++ [.paid side bit]) o
    | .submit b => if completed H = j then .terminal (some (.chosen b H o)) else
        if b = u (completed H) then run D z u j n (H ++ [.submitted b]) o else .terminal none
    | .abandon => .terminal none
    | .stall => .terminal (some .pending)

variable (P : Rules ι β T A E) (publicRecord : T)

def localRule : Agent ι β (A × E) := fun z H o =>
  if P.expertAbandons publicRecord z.2 H then .abandon else
  match P.agent z.1 H o with
  | .query i => if P.allowed H i then .ask i else .abandon
  | .sendBit b => if P.parser H = .agent then .remember .agent b else .abandon
  | .takeExpertBit => if P.parser H = .expert then
      .remember .expert (P.expertBit publicRecord z.2 H) else .abandon
  | .submit b => .submit b
  | .stall => .stall
  | .abandon => .abandon

theorem legal (z : A × E) (H : History β) (o : List (ι × Bool)) (i : ι)
    (h : localRule P publicRecord z H o = .ask i) : P.allowed H i = true := by
  unfold localRule at h
  split at h
  · contradiction
  split at h <;> first | contradiction | (split_ifs at h; all_goals simp_all)

theorem identical (z : A × E) (u : ℕ → β) (j n : ℕ) (H : History β) (o : List (ι × Bool)) :
    run (localRule P publicRecord) z u j n H o =
      P.actualTrace z.1 publicRecord z.2 u j n H o := by
  induction n generalizing H o with
  | zero => rfl
  | succ n ih =>
    rw [run,Rules.actualTrace]
    rw [localRule]
    by_cases hx : P.expertAbandons publicRecord z.2 H = true
    · simp [hx]
    simp only [hx]
    cases P.agent z.1 H o with
    | query i =>
      by_cases h : P.allowed H i = true
      · simp [h,ih]
      · simp [h]
    | sendBit b | takeExpertBit => cases P.parser H <;> simp [ih]
    | submit b => simp [ih]
    | stall | abandon => rfl

end
end PaperMath.Solo

namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Transcript Transcript.Protocol Solo
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

def solo := localRule X.P 0

theorem solo_local (z : A × E) (H : Public ι) (o : List (ι × Bool)) (i : ι)
    (h : X.solo z H o = .ask i) : (X.stage i).val = completed H :=
  X.localQueries H i (legal _ _ z H o i h)

theorem same_tree (hM : X.M = 0) (x : ι → ZMod 2) (z : A × E) (j n : ℕ) :
    run X.solo z (X.answer x) j n [] [] =
      X.P.actualTrace z.1 (X.M.mulVec x) z.2 (X.answer x) j n [] [] := by
  rw [solo,Solo.identical,hM,Matrix.zero_mulVec]

theorem same_trace (hM : X.M = 0) (x : ι → ZMod 2) (z : Sample A E ι) (j n : ℕ) :
    (run X.solo z.1 (X.answer x) j n [] []).evaluate (observedBits x) z.2 =
      X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) j n z.2 (observedBits x) := by
  rw [X.same_tree hM]
  rfl

theorem solo_success (hM : X.M = 0) (x : ι → ZMod 2) (j : ℕ) :
    {z : Sample A E ι | ∃ n H o,
      (run X.solo z.1 (X.answer x) j n [] []).evaluate (observedBits x) z.2 =
        some (.chosen (X.answer x j) H o)} = X.G x j := by
  ext z
  constructor
  · rintro ⟨n,H,o,h⟩
    rw [X.same_trace hM] at h
    refine ⟨n,?_⟩
    rw [← X.P.finiteTrace_erase,h]
    rfl
  · intro hz
    obtain ⟨n,H,o,h,_⟩ := X.P.successTrace_witness _ _ _ _ z hz
    exact ⟨n,H,o,(X.same_trace hM x z j n).trans h⟩

end
end PaperMath.Observation.Experiment
