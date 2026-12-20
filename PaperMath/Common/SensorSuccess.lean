module

public import PaperMath.Common.SensorPlayback

/-! F.6. Success at any stage, errors, the full paid length distribution, and expectation are preserved through random stopping. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory Transcript Transcript.Protocol Fees
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {U : Menu W s} (P : Model U f)

variable (b : Bool) (x : ι → ZMod 2)

def success (j : ℕ) : Set (Space P) :=
  {z | ∃ n, play (tools P) x
    ((P.X b).P.actual z.1.1 ((P.X b).M.mulVec x) z.1.2 ((P.X b).answer x) j n [] []) z.2 =
       some (.chosen ((P.X b).answer x j))}

theorem success_eq (j : ℕ) :
    success P b x j = project (tools P) ⁻¹' (P.X b).G x j := by
  ext z
  simp only [success, playback P b x, Set.mem_ofPred_eq]
  rfl

theorem trace_eq (j n : ℕ) (z : Space P) :
    play (tools P) x
      ((P.X b).P.actualTrace z.1.1 ((P.X b).M.mulVec x) z.1.2 ((P.X b).answer x) j n [] []) z.2 =
      (P.X b).P.finiteTrace z.1.1 ((P.X b).M.mulVec x) z.1.2 ((P.X b).answer x)
        j n (project (tools P) z).2 ((P.X b).data x) :=
  playback P b x _ z

theorem error_eq (hs : 1 ≤ s) (j : ℕ) :
    (source P hs b).real (success P b x j)ᶜ = (P.X b).μ.real ((P.X b).G x j)ᶜ := by
  rw [success_eq, ← Set.preimage_compl]
  exact (simulation_law P hs b).measureReal_preimage ((P.X b).measurable_G x j).compl.nullMeasurableSet

theorem reliable (hs : 1 ≤ s) :
    (source P hs b).real (success P b x (m-1))ᶜ ≤ W.δ := by
  rw [error_eq]
  exact P.reliable b x

theorem paid_distribution (hs : 1 ≤ s) (B : Set ℕ) :
    (source P hs b).real {z | (P.C b).paid x (project (tools P) z) ∈ B} =
    (P.X b).μ.real {z | (P.C b).paid x z ∈ B} :=
  (simulation_law P hs b).measureReal_preimage
    (((P.C b).measurable_paid x) (show MeasurableSet B from MeasurableSet.of_discrete)).nullMeasurableSet

theorem paid_mean (hs : 1 ≤ s) :
    (∫ z, ((P.C b).paid x (project (tools P) z) : ℝ) ∂source P hs b) = (P.C b).meanPaid x :=
  (integral_transport (simulation_law P hs b)
    ((P.C b).paid_integrable W.wpos.le W.γpos (P.budget hs b) x)).2

end
end PaperMath.Sensors.Coupling
