module

public import PaperMath.Common.SensorPlayback

/-! F.6. Identify the final history, including abandonment and incorrect answers, from primitive observations. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory Transcript Transcript.Protocol Fees Bridge Observation


section FinalHistory
variable {ι β T A E : Type*}

def closingTree (P : Rules ι β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β) (lastStage : ℕ) :
    ℕ → History β → Reads ι → QueryTree ι (History β × Reads ι)
  | 0, _, _ => .terminal none
  | n+1, H, r =>
    if P.expertAbandons t e H then .terminal (some (H,r)) else
    match P.agent a H r with
    | .query i => if P.allowed H i then
        .query i (fun c => closingTree P a t e truth lastStage n H (r ++ [(i,c)]))
      else .terminal none
    | .sendBit b => if P.parser H = .agent then
        closingTree P a t e truth lastStage n (H ++ [.paid .agent b]) r else .terminal none
    | .takeExpertBit => if P.parser H = .expert then
        closingTree P a t e truth lastStage n (H ++ [.paid .expert (P.expertBit t e H)]) r else .terminal none
    | .submit b => if completed H = lastStage ∨ b ≠ truth (completed H) then .terminal (some (H,r))
        else closingTree P a t e truth lastStage n (H ++ [.submitted b]) r
    | .abandon => .terminal (some (H,r))
    | .stall => .terminal none

theorem closing_eq (x : ι → Bool) (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (j n : ℕ) (H : History β) (r : Reads ι) (w : Noise ι) :
    (closingTree P a t e truth j n H r).evaluate x w = Path.stop x P a t e truth j n H r w := by
  induction n generalizing H r w with
  | zero => rfl
  | succ n ih =>
    rw [closingTree, Path.stop]
    split
    · rfl
    · cases P.agent a H r <;> simp only <;>
        first | rfl | (split <;> first | rfl | exact ih _ _ _)
end FinalHistory

variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {U : Menu W s} (P : Model U f)

def stopped (b : Bool) (x : ι → ZMod 2) (z : Space P) (n : ℕ) :=
  play (tools P) x
    (closingTree (P.X b).P z.1.1 ((P.X b).M.mulVec x) z.1.2 ((P.X b).answer x)
      (m-1) n [] []) z.2

theorem stopped_eq (b : Bool) (x : ι → ZMod 2) (z : Space P) (n : ℕ) :
    stopped P b x z n = Path.stop ((P.X b).data x) (P.X b).P z.1.1
      ((P.X b).M.mulVec x) z.1.2 ((P.X b).answer x) (m-1) n [] [] (project (tools P) z).2 := by
  rw [stopped, playback P b x, closing_eq]

theorem termination (hs : 1 ≤ s) (b : Bool) (x : ι → ZMod 2) :
    ∀ᵐ z ∂source P hs b, ∃ H n, stopped P b x z n =
      some (H, (P.C b).reads x (project (tools P) z)) ∧
      paidLength H = (P.C b).paid x (project (tools P) z) := by
  filter_upwards [pull_ae (simulation_law P hs b) (P.ends b x)] with z hz
  obtain ⟨H, hH, n, hn⟩ := hz
  exact ⟨H,n,(stopped_eq P b x z n).trans hn,hH⟩

end
end PaperMath.Sensors.Coupling
