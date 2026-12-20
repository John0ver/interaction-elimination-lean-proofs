module

public import PaperMath.Common.BridgeViewTotals
public import PaperMath.Common.BridgeViewExpenses
public import PaperMath.Common.BridgeViewEndpoint

/-! Each actual paid stage is covered by the endpoint ledger. Each block tally is covered by the corresponding recorded observations. -/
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

def earned {M : ℝ} (hM : 0 ≤ M) (j : Fin m) (x : Word ι)
    (g : Public ι → List (ι × Bool) → ℝ)
    (hg : ∀ K o, 0 ≤ g K o ∧ g K o ≤ M) : Test (X.answer x j.val) M where
  reward
    | some (.chosen v K o) => if v = X.answer x j.val then g K o else 0
    | _ => 0
  bounds r := by
    cases r with
    | none => exact ⟨le_rfl,hM⟩
    | some r =>
      cases r with
      | pending => exact ⟨le_rfl,hM⟩
      | chosen v K o =>
        dsimp only
        split
        · exact hg _ _
        · exact ⟨le_rfl,hM⟩
  support r h := by
    cases r with
    | none => rfl
    | some r =>
      cases r with
      | pending => rfl
      | chosen v K o =>
        have hn : v ≠ X.answer x j.val := fun he => h K o (by rw [he])
        simp [hn]

def marked : Family X 1 := fun j x => earned X zero_le_one j x
  (fun K _ => bitStage K j) fun K _ => ⟨bitStage_nonneg K j,by unfold bitStage; split <;> norm_num⟩

def recorded (k : ℕ) : Family X k := fun j x => earned X (Nat.cast_nonneg _) j x
  (fun _ o => min (tally (X.blockMask j) o : ℝ) k)
    fun _ _ => ⟨le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _),min_le_right _ _⟩

variable (C : X.Ledger) {w γ K : ℝ}

def terminates := ∀ x, ∀ᵐ z ∂X.μ, ∃ L, endpoint C x z L

theorem marked_le (hend : terminates X C) (x : Word ι) :
    ∀ᵐ z ∂X.μ, ∑ j, actual X (marked X) j x z ≤ (C.paid x z:ℝ) := by
  filter_upwards [hend x] with z hz
  obtain ⟨L,hL⟩ := hz
  rw [← hL.1]
  apply le_trans _ (bitStage_sum (m := m) L)
  apply Finset.sum_le_sum
  intro j _
  by_cases h : z ∈ X.G x j.val
  · obtain ⟨n,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ z h
    have hp := prefix_endpoint X x n C z hL j H o he
    simp only [actual,record,ht,marked,earned,↓reduceIte]
    by_cases hb : j.val ∈ paidStages 0 H
    · simp [bitStage,hb,paidStages_subset hp hb]
    simpa only [bitStage,ite_eq_right hb] using bitStage_nonneg L j
  · have he : record X x j.val z = none := by
      rw [record,Rules.successTrace,ite_eq_right h]
    rw [actual,he,Test.none]
    exact bitStage_nonneg _ _

theorem recorded_le (k : ℕ) (x : Word ι) :
    ∀ᵐ z ∂X.μ, ∑ j, actual X (recorded X k) j x z ≤ ∑ i, (C.queries x z i:ℝ) := by
  filter_upwards [C.records x] with z hz
  change _ ≤ ∑ i, (countAt i (C.reads x z):ℝ)
  rw [sum_queries,← X.tally_partition,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : z ∈ X.G x j.val
  · obtain ⟨n,H,o,he,ht⟩ := X.P.successTrace_witness _ _ _ _ z h
    obtain ⟨u,hu⟩ := (hz j.val (by omega) n H o he).1
    simp only [actual,record,ht,recorded,earned,↓reduceIte]
    apply le_trans (min_le_left _ _)
    rw [← hu]
    simp [tally]
  · have he : record X x j.val z = none := by
      rw [record,Rules.successTrace,ite_eq_right h]
    rw [actual,he,Test.none]
    exact Nat.cast_nonneg _

theorem marked_cost (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ)
    (hK : C.Budget w γ K) : amount X (marked X) ≤ cost X C :=
  amount_le X (marked X) (fun x z => (C.paid x z:ℝ))
    (C.paid_integrable hw.le hg hK) (marked_le X C hend)

theorem recorded_cost (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (k : ℕ) :
    amount X (recorded X k) ≤ queries X C := by
  have hi (x i) := C.queries_integrable hw hg.le hK x i
  apply (amount_le X (recorded X k) (fun x z => ∑ i, (C.queries x z i:ℝ))
    (fun x => integrable_finsetSum _ fun i _ => hi x i) (recorded_le X C k)).trans_eq
  unfold queries Ledger.meanQueries
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (fun t => prior x * t) (integral_finsetSum _ fun i _ => hi x i)

end Opening
end ViewTest

end
end PaperMath.Bridge
