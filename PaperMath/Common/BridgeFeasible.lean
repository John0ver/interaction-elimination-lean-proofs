module

public import PaperMath.Common.BridgeAllFees
public import PaperMath.Common.BridgeMajority

/-! For any strictly positive risk target a fixed zero-label lesson suffices to make every class nonempty. No price matching or confidence regime is necessary for the identity. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
open scoped ENNReal
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m} {f : Profile ι}

namespace AllFees
variable (W : Workflow ι ρ m)

theorem feasible : (classes W).linear.Nonempty := by
  have hR : 0 < (Fintype.card ι:ℝ) := by
    exact_mod_cast (by have := W.large; omega : 0 < Fintype.card ι)
  obtain ⟨n,hn⟩ := exists_nat_gt (-32 * Real.log (W.δ / (Fintype.card ι:ℝ)))
  have h : (Fintype.card ι:ℝ) * Real.exp (-((n+1:ℕ):ℝ)/32) ≤ W.δ := by
    rw [mul_comm, ← le_div_iff₀ hR]
    apply (Real.le_log_iff_exp_le (div_pos W.δpos hR)).mp
    push_cast
    linarith
  exact ⟨_,Strategy.linear_mem _ (Majority.feasible W _ (Nat.succ_pos n) h).1
    (Majority.empty W _)⟩

theorem all_three :
    cost W .ongoing = ENNReal.ofReal (classes W).ad ∧
    cost W .initial = ENNReal.ofReal (classes W).pre ∧
    cost W .linear = ENNReal.ofReal (classes W).lin := three (feasible W)

theorem world_nonneg (k : Kind) : 0 ≤ Fees.optimum (profiles W k) := by
  have hl := feasible W
  have hi := hl.mono (classes W).linear_initial
  refine Fees.lower ?_ (fun _ => nonneg)
  cases k with
  | ongoing => exact hi.mono (classes W).initial_ongoing
  | initial => exact hi
  | linear => exact hl

theorem finite (k : Kind) :
    cost W k ≠ ∞ ∧ (cost W k).toReal = Fees.optimum (profiles W k) := by
  have e : cost W k = ENNReal.ofReal (Fees.optimum (profiles W k)) := by
    cases k with
    | ongoing => exact (all_three W).1
    | initial => exact (all_three W).2.1
    | linear => exact (all_three W).2.2
  rw [e]
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (world_nonneg W k)⟩

theorem equation_22 :
    cost W .ongoing ≤ cost W .initial ∧ cost W .initial ≤ cost W .linear := by
  obtain ⟨ha,hb,hc⟩ := all_three W
  rw [ha,hb,hc]
  obtain ⟨h₁,h₂⟩ := (classes W).equation_22
    (a := 0) (fun _ h => nonneg (k := .ongoing) (W := W) h) (feasible W)
  exact ⟨ENNReal.ofReal_le_ofReal h₁,ENNReal.ofReal_le_ofReal h₂⟩

end AllFees

end
end PaperMath.Bridge
