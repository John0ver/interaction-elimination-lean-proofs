module

public import PaperMath.Common.CalibrationGeometry
public import PaperMath.Common.BCHAsymptotic
public import PaperMath.Common.BCHExperiment
public import PaperMath.Common.OddMajority

/-! F.3–F.4 and F.47. The leading bit adds a stage and a logarithmic
term; all estimates are uniform in the positive number of batches. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open Filter Topology
open scoped Classical
variable {r m h : ℕ}

def N (m r : ℕ) := 1 + m*r
def Λ (m r : ℕ) := BCH.scale (m+1) r
def H (r : ℕ) := Real.sqrt r * Real.log ((r:ℝ)+1)
def L (m r : ℕ) := BCH.L (m+1) r
def P (m r : ℕ) := Real.log 2 + BCH.acq m r

theorem expand (m r : ℕ) : Λ m r = ((m:ℝ)+1) * H r := by
  simp [Λ,H,BCH.scale,mul_assoc]

theorem total_le (m : ℕ) (hr : 1 ≤ r) : N m r ≤ (m+1)*r := by
  rw [N,Nat.add_mul]; omega

theorem log_total (m : ℕ) (hr : 1 ≤ r) :
    (N m r : ℝ)+1 ≤ ((r:ℝ)+1)^(m+1) ∧
    Real.log ((N m r:ℝ)+1) ≤ ((m:ℝ)+1) * Real.log ((r:ℝ)+1) ∧
    ((m:ℝ)+1) * Real.log ((r:ℝ)+1) ≤ Λ m r := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : (N m r : ℝ)+1 ≤ ((r:ℝ)+1)^(m+1) := by
    apply le_trans (add_le_add_left (Nat.cast_le.mpr (total_le m hr)) _)
    rw [Nat.cast_mul,add_comm,add_comm (r:ℝ)]
    exact one_add_mul_le_pow (by linarith) _
  have he := Real.log_le_log (by positivity) hx
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at he
  rw [expand,H]
  exact ⟨hx,he,mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Real.log_nonneg (by simp)) (Real.one_le_sqrt.mpr h))
    (by positivity)⟩

theorem price_bounds (m : ℕ) (hr : 1 ≤ r) :
    32 * Λ m r ≤ L m r ∧ L m r ≤ 128 * Λ m r ∧
    BCH.price (m+1) r * L m r = Real.log 2 ∧
    Real.log ((N m r:ℝ)+1) ≤ L m r :=
  ⟨(BCH.appendix_F42 _ hr).1,(BCH.appendix_F42 _ hr).2,
    BCH.price_eq (Nat.succ_pos _) hr,
    (Real.log_le_log (by positivity : 0 < (N m r:ℝ)+1)
      (add_le_add_left (Nat.cast_le.mpr (total_le m hr)) _)).trans
      (BCH.log_bound (Nat.succ_pos _) hr)⟩

theorem ratio (hm : 1 ≤ m) (hr : 1 ≤ r) :
    L m r / (N m r:ℝ) ≤ 256 * (Real.log ((r:ℝ)+1) / Real.sqrt r) := by
  have hN : (0:ℝ) < N m r := Nat.cast_pos.mpr (by unfold N; omega)
  have hmr : (0:ℝ) < ((m+1)*r:ℕ) := by positivity
  have hratio := (BCH.confidence_ratio (m := m+1) (Nat.succ_pos _) hr).2
  have he : (((m+1)*r:ℕ):ℝ) ≤ 2 * N m r := by
    exact_mod_cast (show (m+1)*r ≤ 2 * N m r by
      rw [Nat.add_mul,N]
      have := Nat.le_mul_of_pos_left r hm
      omega)
  have hp : 0 ≤ L m r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 32)
    (BCH.scale_nonneg _ _)).trans (price_bounds m hr).1
  calc
    _ ≤ 2 * (BCH.L (m+1) r / (((m+1)*r:ℕ):ℝ)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hN hmr]
      unfold L at *
      linarith only [mul_le_mul_of_nonneg_left he hp]
    _ ≤ _ := by linarith only [hratio]

theorem sublinear (k : ℕ → ℕ) (hk : ∀ r, 1 ≤ k r) :
    Tendsto (fun r => L (k r) r / (N (k r) r:ℝ)) atTop (𝓝 0) := by
  have ht := BCH.log_limit.const_mul 256
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact div_nonneg ((mul_nonneg (by norm_num) (BCH.scale_nonneg _ _)).trans
      (price_bounds _ hr).1) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact ratio (hk _) hr

end
end PaperMath.Calibration
