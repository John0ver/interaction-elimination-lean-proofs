module

public import PaperMath.Common.TranscriptNoise

/-! F.6. Binary series for each probability in the closed unit interval, including both endpoints. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open Filter Topology


def tailProb (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n+1 => if 1/2 ≤ tailProb p n then 2*tailProb p n - 1 else 2*tailProb p n

def digit (p : ℝ) (n : ℕ) : Bool := decide (1/2 ≤ tailProb p n)

def term (p : ℝ) (n : ℕ) : ℝ := if digit p n then (1/2:ℝ)^(n+1) else 0

theorem tail_bounds {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    0 ≤ tailProb p n ∧ tailProb p n ≤ 1 := by
  induction n with
  | zero => exact ⟨h0,h1⟩
  | succ n ih =>
    rw [tailProb]
    split <;> constructor <;> linarith [ih.1,ih.2]

theorem partial_sum (p : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, term p i = p - (1/2:ℝ)^n * tailProb p n := by
  induction n with
  | zero => simp [tailProb]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,tailProb]
    simp only [term, digit, decide_eq_true_eq, pow_succ]
    split <;> ring

theorem term_nonneg (p : ℝ) (n : ℕ) : 0 ≤ term p n := by
  unfold term
  split <;> positivity

theorem digit_sum {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : HasSum (term p) p := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (term_nonneg p)]
  have hl : Tendsto (fun n : ℕ => (1/2:ℝ)^n * tailProb p n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    · exact fun n => mul_nonneg (by positivity) (tail_bounds h0 h1 n).1
    · exact fun n => mul_le_of_le_one_right (by positivity) (tail_bounds h0 h1 n).2
  simp_rw [partial_sum]
  simpa using (tendsto_const_nhds (x := p)).sub hl

end
end PaperMath.Sensors.Coupling
