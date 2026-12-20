module

public import PaperMath.Common.SensorBatch

/-! F.6. Every adaptive query tree gives the same result for every realization of the simulated replies, without changing private tapes. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory Transcript Transcript.Protocol Fees


section Playback
variable {ι I β : Type*} {s : ℕ} (T : I → Tool ι s) (x : ι → ZMod 2)

def play : QueryTree I β → Stream T → Option β
  | .terminal a, _ => a
  | .query i k, w => play (k (reply (T i) x (w 0 i))) (fun j => w (j+1))

theorem play_eq (q : I → Bool) (hq : ∀ i, q i = (T i).trueBit x)
    (a : QueryTree I β) (w : Stream T) :
    play T x a w = a.evaluate q (process T w) := by
  induction a generalizing w with
  | terminal => rfl
  | query i k ih =>
    rw [play, QueryTree.evaluate, reply_eq, hq]
    exact ih _ _
end Playback

variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {U : Menu W s} (P : Model U f)

def tools (k : P.Key) : Tool ι s := (P.supplied k).choose_spec.choose

theorem tools_spec (b : Bool) (k : P.Key) :
    U.legal ((P.X b).slot k) (tools P k) ∧ (P.X b).p k = (tools P k).noise ∧
      ∀ x, (P.X b).data x k = (tools P k).trueBit x := by
  have h := (P.supplied k).choose_spec.choose_spec
  refine ⟨?_, (h.2 b).2⟩
  rw [(h.2 b).1]
  exact h.1

theorem available_coordinates (b : Bool) (k : P.Key) (i : ι) (hi : i ∈ (tools P k).support) :
    W.stage i = (P.X b).slot k :=
  Fin.ext ((tools_spec P b k).1.1 i hi)

abbrev Space := Trial (tools P) P.A P.E
def source (hs : 1 ≤ s) (b : Bool) : Measure (Space P) :=
  joint (tools P) W.p hs W.noise (P.X b).privateA (P.X b).privateE

instance source_probability (hs : 1 ≤ s) (b : Bool) : IsProbabilityMeasure (source P hs b) := by
  unfold source joint
  infer_instance

theorem simulation_law (hs : 1 ≤ s) (b : Bool) :
    MeasurePreserving (project (tools P)) (source P hs b) (P.X b).μ :=
  joint_map (tools P) W.p hs W.noise _ _ _ (P.X b).nonnegative (P.X b).le_one
    fun k => (tools_spec P b k).2.1

theorem playback {β : Type*} (b : Bool) (x : ι → ZMod 2) (a : QueryTree P.Key β)
    (z : Space P) :
    play (tools P) x a z.2 = a.evaluate ((P.X b).data x) (project (tools P) z).2 :=
  play_eq _ _ _ (fun k => (tools_spec P b k).2.2 x) _ _

end
end PaperMath.Sensors.Coupling
