module

public import PaperMath.Common.BridgeSingleCount
public import PaperMath.Common.BridgeSingleLimits

/-! H.15–H.16. The cost on the successful emission event is bounded by the full conditional cost, including failure. -/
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

abbrev billed (k : ℕ) (w : Noise ι) :=
  EndView.test v.2.1.val (capped X .queries k v.2.1).g
    (stopped X v.1.1 x v.2.1.val k (q X v).1 (q X v).2 w)

theorem accepted_le (k : ℕ) (w : Noise ι) :
    (amountAt X v x k w : ℝ) ≤ billed X v x k w := by
  by_cases hw : w ∈ Aₖ X v x k
  · obtain ⟨K,o,he⟩ := hw
    have hc : completed (q X v).1 = v.2.1.val := state_completed X v.1 v.2.1 v.2.2
    have hs : stopped X v.1.1 x v.2.1.val k (q X v).1 (q X v).2 w = some (K,o) :=
      Path.stops_of_submission _ _ _ _ _ _ _ _ _ _ _ _ he le_rfl hc.le (fun _ => rfl)
    obtain ⟨_,hh,hn,_⟩ :=
      (trace_shape X v.1.1 x v.2.1 v.2.1.val k (q X v).1 (q X v).2 hc.le).evaluate
        (observedBits x) w (.chosen _ K o) he
    have hp : tally (X.blockMask v.2.1) (q X v).2 = 0 := no_prior X v.2.2 v.2.1 v.1
    rw [hp,zero_add] at hn
    simp only [amountAt,he,acceptedCount,↓reduceIte,billed,hs,EndView.test,hh,
      capped,expense,qty,both,le_min_iff,le_refl,true_and]
    exact (Nat.cast_le.mpr hn).trans (by linarith)
  · rw [amount_zero X v x hw,Nat.cast_zero]
    exact (test_bounds _ _ (capped X .queries k v.2.1).bounds _).1

def partCharge (k : ℕ) (w : Noise ι) := (amountAt X v x k w : ℝ)

theorem charge_measurable (k : ℕ) : Measurable (partCharge X v x k) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (amount_measurable X v x k)

theorem charge_int (k : ℕ) : Integrable (partCharge X v x k) X.noise := by
  apply (stage_int X v.1.1 x v.2.1.val (capped X .queries k v.2.1) k (q X v).1
    (q X v).2).mono' (charge_measurable X v x k).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [partCharge,Real.norm_of_nonneg (Nat.cast_nonneg (amountAt X v x k w))]
  exact accepted_le X v x k w

theorem charge_bound (k : ℕ) :
    (∫ w, partCharge X v x k w ∂X.noise) ≤ countMean X v x k := by
  unfold countMean
  rw [avg_eq]
  exact integral_mono (charge_int X v x k)
    (stage_int X _ _ _ (capped X .queries k v.2.1) _ _ _) (accepted_le X v x k)

theorem charge_increasing (w : Noise ι) :
    Monotone (fun k => partCharge X v x k w) := by
  intro k l h
  simp only [partCharge,amount_eq,Nat.cast_le]
  by_cases hw : w ∈ Aₖ X v x k
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem (part_inc X v x _ h hw)]
  · rw [Set.indicator_of_notMem hw]
    exact Nat.zero_le _

theorem final_charge (w : Noise ι) :
    (⨆ k, partCharge X v x k w) = (A₀ X v x).indicator (fun u => (N X v x u : ℝ)) w := by
  have hu (k) : partCharge X v x k w ≤
      (A₀ X v x).indicator (fun u => (N X v x u : ℝ)) w := by
    by_cases hw : w ∈ Aₖ X v x k
    · rw [Set.indicator_of_mem (show w ∈ A₀ X v x from Set.mem_iUnion.mpr ⟨k,hw⟩)]
      simp only [partCharge,amount_eq,Set.indicator_of_mem hw,le_refl]
    · rw [partCharge,amount_zero X v x hw,Nat.cast_zero]
      exact Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _
  have hB : BddAbove (Set.range fun k => partCharge X v x k w) :=
    ⟨_,by rintro _ ⟨k,rfl⟩; exact hu k⟩
  refine le_antisymm (ciSup_le hu) ?_
  by_cases hw : w ∈ A₀ X v x
  · rw [Set.indicator_of_mem hw]
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
    exact le_trans (by simp only [partCharge,amount_eq,Set.indicator_of_mem hk,le_refl])
      (le_ciSup hB k)
  rw [Set.indicator_of_notMem hw]
  exact (Nat.cast_nonneg _).trans (le_ciSup hB 0)

theorem on_success (hf : BddAbove (Set.range (countMean X v x))) :
    IntegrableOn (fun w => (N X v x w : ℝ)) (A₀ X v x) X.noise ∧
    (∫ w in A₀ X v x, (N X v x w : ℝ) ∂X.noise) ≤ meanAt X v x := by
  have hb (k) : (∫ w, partCharge X v x k w ∂X.noise) ≤ meanAt X v x :=
    (charge_bound X v x k).trans (le_ciSup hf k)
  obtain ⟨_,hi,he⟩ := finite_limit (partCharge X v x) (charge_measurable X v x)
    (charge_int X v x) (fun _ _ => Nat.cast_nonneg _) (charge_increasing X v x) hb
  simp_rw [final_charge] at hi he
  rw [integral_indicator (emits_measurable X v x (target X v x))] at he
  exact ⟨(integrable_indicator_iff (emits_measurable X v x (target X v x))).mp hi,he⟩
end Single

end
end PaperMath.Bridge
