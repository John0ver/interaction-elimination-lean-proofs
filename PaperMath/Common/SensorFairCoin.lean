module

public import PaperMath.Common.SensorMismatch
public import PaperMath.Common.SensorDyadic
public import PaperMath.Common.SensorPacket

/-! F.6. The private flip has the exact prescribed probability and is determined almost surely by finitely many fresh fair bits. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory


def firstTrue (p : ℝ) (n : ℕ) :=
  if digit p n then mismatch (digit p) n else ∅

def heads (p : ℝ) := ⋃ n, firstTrue p n

theorem subset_mismatch (p : ℝ) (n : ℕ) : firstTrue p n ⊆ mismatch (digit p) n := by
  unfold firstTrue
  split <;> simp

theorem measurable_first (p : ℝ) (n : ℕ) : MeasurableSet (firstTrue p n) := by
  unfold firstTrue
  split
  · exact measurable_mismatch _ _
  · exact MeasurableSet.empty

theorem measurable_heads (p : ℝ) : MeasurableSet (heads p) :=
  MeasurableSet.iUnion (measurable_first p)

theorem first_mass (p : ℝ) (n : ℕ) : fair (firstTrue p n) = ENNReal.ofReal (term p n) := by
  unfold firstTrue term
  split
  · exact mismatch_mass _ _
  · simp

theorem heads_mass {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : fair.real (heads p) = p := by
  have hd : Pairwise (Function.onFun Disjoint (firstTrue p)) := by
    intro n m h
    exact (mismatch_disjoint (digit p) h).mono (subset_mismatch p n) (subset_mismatch p m)
  have hs := digit_sum h0 h1
  rw [measureReal_def,heads,measure_iUnion hd (measurable_first p)]
  simp_rw [first_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (term_nonneg p) hs.summable,hs.tsum_eq,ENNReal.toReal_ofReal h0]

theorem identified (p : ℝ) (w : ℕ → Bool) (n : ℕ) (hn : w ∈ mismatch (digit p) n) :
    (w ∈ heads p ↔ digit p n = true) := by
  constructor
  · intro hw
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hw
    have hjn : j = n := by
      by_contra h
      exact Set.disjoint_left.mp (mismatch_disjoint (digit p) h) (subset_mismatch _ _ hj) hn
    subst j
    by_contra hh
    simp [firstTrue,hh] at hj
  · exact fun hh => Set.mem_iUnion.mpr ⟨n,by simpa [firstTrue,hh] using hn⟩

theorem finite_decision (p : ℝ) :
    ∀ᵐ w ∂fair, ∃ n : ℕ, ∀ w' : ℕ → Bool, (∀ i ≤ n, w' i = w i) →
      (w' ∈ heads p ↔ w ∈ heads p) := by
  filter_upwards [almost_sure_mismatch (digit p)] with w hw
  obtain ⟨n,hn⟩ := hw
  refine ⟨n,fun w' he => ?_⟩
  have hn' : w' ∈ mismatch (digit p) n := by
    rw [first_change] at hn ⊢
    exact ⟨fun j hj => (he j hj.le).trans (hn.1 j hj),by rw [he n le_rfl]; exact hn.2⟩
  rw [identified p w n hn,identified p w' n hn']

variable {ι : Type*} {s : ℕ} (t : Tool ι s) (p : ι → ℝ)

theorem private_coin (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) :
    fair.real (heads (drift t p)) = drift t p ∧
    (∀ᵐ w ∂fair, ∃ n : ℕ, ∀ w' : ℕ → Bool, (∀ i ≤ n, w' i = w i) →
      (w' ∈ heads (drift t p) ↔ w ∈ heads (drift t p))) := by
  have h0 : ∀ i, 0 ≤ rates t p i := fun i => by unfold rates; linarith [(hp i.val).1]
  have hu : ∀ i, rates t p i ≤ 3/8 := fun i => (hp i.val).2
  have h := extra_spec (small_error hs t.card _ h0 hu) t.window
  exact ⟨heads_mass h.1 h.2.1,finite_decision _⟩

end
end PaperMath.Sensors.Coupling
