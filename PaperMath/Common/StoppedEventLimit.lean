module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Actual observation-count truncations of successful stopped events. These
lemmas pass bounded-prefix comparisons to arbitrary finite successful histories. -/
@[expose] public section
namespace PaperMath
namespace StoppedEventLimit
noncomputable section
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def truncation (E : Set Ω) (N : Ω → ℕ) (n : ℕ) : Set Ω := E ∩ {ω | N ω ≤ n}

omit [MeasurableSpace Ω] in
theorem truncation_mono (E : Set Ω) (N : Ω → ℕ) : Monotone (truncation E N) := by
  intro n m hnm ω hω
  exact ⟨hω.1, hω.2.trans hnm⟩

omit [MeasurableSpace Ω] in
theorem truncation_union (E : Set Ω) (N : Ω → ℕ) :
    (⋃ n : ℕ, truncation E N n) = E := by
  ext ω
  simp only [mem_iUnion, truncation, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hE, _⟩
    exact hE
  · intro hE
    exact ⟨N ω, hE, le_rfl⟩

theorem measurableSet_truncation {E : Set Ω} (hE : MeasurableSet E)
    {N : Ω → ℕ} (hN : Measurable N) (n : ℕ) : MeasurableSet (truncation E N n) :=
  hE.inter (measurableSet_le hN measurable_const)

/-- The equality does not require a common deterministic observation cap. -/
theorem weighted_mass_eq_iSup (mu : Measure Ω) (E : Set Ω) (N : Ω → ℕ)
    (k : Ω → ℝ≥0∞) :
    (∫⁻ ω in E, k ω ∂mu) = ⨆ n : ℕ, ∫⁻ ω in truncation E N n, k ω ∂mu := by
  calc
    _ = ∫⁻ ω in ⋃ n : ℕ, truncation E N n, k ω ∂mu := by rw [truncation_union]
    _ = _ := setLIntegral_iUnion_of_directed k (truncation_mono E N).directed_le

theorem bounded_comparison_passes_to_limit (mu : Measure Ω) (E : Set Ω)
    (N : Ω → ℕ) (k : Ω → ℝ≥0∞) (delta : ℝ≥0∞)
    (hbound : ∀ n, (∫⁻ ω in truncation E N n, k ω ∂mu) ≤ delta) :
    (∫⁻ ω in E, k ω ∂mu) ≤ delta := by
  rw [weighted_mass_eq_iSup mu E N k]
  exact iSup_le hbound

/-- The expert compatibility mass is retained outside the integral. No lower
bound on it, division by it, or independence of future success is required. -/
theorem scaled_comparison_passes_to_limit (mu : Measure Ω) (E : Set Ω)
    (N : Ω → ℕ) (k : Ω → ℝ≥0∞) (a delta : ℝ≥0∞)
    (hbound : ∀ n, a * (∫⁻ ω in truncation E N n, k ω ∂mu) ≤ delta) :
    a * (∫⁻ ω in E, k ω ∂mu) ≤ delta := by
  rw [weighted_mass_eq_iSup mu E N k, ENNReal.mul_iSup]
  exact iSup_le hbound

end
end StoppedEventLimit
end PaperMath
