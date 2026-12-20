module

public import PaperMath.Common.BitObservationLaw
public import PaperMath.Common.SensorSuccess
public import PaperMath.Common.SensorTermination
public import PaperMath.Common.SensorSimFee
public import PaperMath.Common.SensorFairCoin

/-! F.6. Full protocol coupling for paid transcripts, fixed linear descriptions, success and error, and actual fees. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory Transcript Transcript.Protocol Fees Observation BSC BoundedBlock


theorem per_bit {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : 1/8 ≤ p ∧ p ≤ 3/8) (c : Bool) :
    Odd (trials s) ∧ (∑ r, bitObservationLaw p c (trials s) r *
      if majorityBit r ≠ c then 1 else 0) ≤ 1 / (32 * (s:ℝ)) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact ⟨repetitions_odd _, (bitObservationLaw_majority_error (by linarith [hp.1]) hp.2
    c (trials s) (repetitions_pos _)).trans (repetitions_error (by linarith))⟩

variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {U : Menu W s} (P : Model U f)

/-- Simulated histories include abandoning and failing runs. The actual
communication and the charge for the realized observation list are joint. -/
theorem stopped_cost (hs : 1 ≤ s) (b : Bool) (x : ι → ZMod 2) :
    ∀ᵐ z ∂source P hs b, ∃ H n r, stopped P b x z n = some (H,r) ∧
      paidLength H = (P.C b).paid x (project (tools P) z) ∧
      charge P b x (project (tools P) z) = W.γ * (paidLength H : ℝ) +
        W.w * ∑ k : P.Key, ((tools P k).cost : ℝ) * (countAt k r : ℝ) ∧
      charge P b x (project (tools P) z) ≤
        overhead s * (P.C b).bill W.w W.γ x (project (tools P) z) := by
  filter_upwards [termination P hs b x] with z hz
  obtain ⟨H,n,h,hH⟩ := hz
  refine ⟨H,n,_,h,hH,?_,charge_bound P b x hs _⟩
  rw [hH]
  rfl

theorem fixed_label (L : P.Linear) (hs : 1 ≤ s) (b : Bool) (x : ι → ZMod 2) :
    ∀ᵐ z ∂source P hs b, ∃ H n r, stopped P b x z n = some (H,r) ∧
      (L.code b).emit z.1 x =
        (if (L.code b).leaf (paidWord H) then some (paidWord H) else none) ∧
      (z ∈ success P b x (m-1) → ((L.code b).emit z.1 x).isSome) ∧
      ∀ word, (L.code b).emit z.1 x = some word →
        word.length ≤ paidLength H ∧ (L.code b).decode z.1 word = L.S.mulVec x := by
  rw [success_eq]
  filter_upwards [pull_ae (simulation_law P hs b) (L.emitted b x),
    pull_ae (simulation_law P hs b) ((L.code b).success x),
    pull_ae (simulation_law P hs b) ((L.code b).charged x)] with z hz hsuc hc
  obtain ⟨H,⟨hp,n,hn⟩,he⟩ := hz
  refine ⟨H,n,_,(stopped_eq P b x z n).trans hn,he,hsuc,fun word hw => ?_⟩
  exact ⟨(hc word hw).trans_eq hp.symm,(L.code b).lossless z.1 x word hw⟩

theorem adaptive_F6 (hs : 1 ≤ s) :
    worst (profile P hs) ≤ overhead s * worst f ∧
    ∀ b x, profile P hs x b ≤ overhead s * f x b ∧
      (source P hs b).real (success P b x (m-1))ᶜ ≤ W.δ ∧
      ∀ B : Set ℕ, (source P hs b).real {z | (P.C b).paid x (project (tools P) z) ∈ B} =
        (P.X b).μ.real {z | (P.C b).paid x z ∈ B} :=
  ⟨worst_bound P hs, fun b x => ⟨mean_bound P b x hs,reliable P b x hs,paid_distribution P b x hs⟩⟩

end
end PaperMath.Sensors.Coupling
