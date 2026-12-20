module

public import PaperMath.Common.BridgeRetainLaw
public import PaperMath.Common.AcquisitionInformation

/-! M.2–M.3. Uniform prior entropy after retention, the exact conditional mutual information identity and its support bound. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning


namespace Retention

variable {Ω ι σ : Type*} [MeasurableSpace Ω] [Fintype ι] {m : ℕ}

namespace Source
variable (R : Source Ω ι σ)

/-- The information and entropy bounds on the event, all in bits. -/
theorem information {M : ℕ} (hM : R.T.card ≤ M) :
    let p := retainedLaw R.law
    let H := fun q : ↥R.T → ℝ => finiteEntropy q / Real.log 2
    (Fintype.card ι : ℝ) + Real.logb 2 (R.μ.real R.E) ≤
        finiteEntropy (marginal p Prod.fst) / Real.log 2 ∧
    Acquisition.information p Prod.fst Prod.snd ≤ H (marginal p Prod.snd) ∧
      H (marginal p Prod.snd) ≤ Real.logb 2 (M:ℝ) := by
  intro p H
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨?_,Acquisition.info_le _ R.rate_nonneg Prod.fst Prod.snd,?_⟩
  · have h := retained_world_entropy_lower R.law R.law_nonneg R.law_uniform R.event_pos
    rw [R.event_mass] at h
    rw [Real.logb,add_div' _ _ _ h₂.ne',div_le_div_iff_of_pos_right h₂]
    exact h
  · have hm : (Finset.univ.filter
        (fun s => 0 < marginal p Prod.snd s)).card ≤ M :=
      (Finset.card_le_univ _).trans (by simpa using hM)
    exact div_le_div_of_nonneg_right
      (finiteEntropy_le_log_support _ (marginal_nonneg R.rate_nonneg Prod.snd)
        ((marginal_sum p Prod.snd).trans R.rate_total) hm) h₂.le

theorem entropy_identity :
    let p := retainedLaw R.law
    Acquisition.information p Prod.fst Prod.snd =
      finiteEntropy (marginal p Prod.fst) / Real.log 2 -
        (finiteEntropy p - finiteEntropy (marginal p Prod.snd)) / Real.log 2 := by
  intro p
  have h : finiteEntropy (marginal p (fun u => (u.2,u.1))) = finiteEntropy p := by
    have hh := entropy_eq_of_fibers p (fun u => (u.2,u.1)) id
      (by intro u v; simp [Prod.ext_iff,and_comm])
    have hid : marginal p id = p := by
      funext u
      unfold marginal
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv
        exact ite_eq_right hv
      · simp
    rwa [hid] at hh
  rw [Acquisition.information,conditional_entropy_identity R.rate_nonneg,h,sub_div]

end Source
end Retention

end
end PaperMath.Bridge
