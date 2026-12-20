module

public import PaperMath.Common.BridgeViewSlice

/-! Choose costs and error from the actual finite cutoffs. Finite expected observations are needed only to take a real-valued supremum. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} {Ω : Type*} [MeasurableSpace Ω]

namespace Slice
variable (s : Slice X Ω)

def entropy : ℝ := finiteEntropy (dist s.μ s.label) / Real.log 2
def error : ℝ := 1 - ⨆ k, ∫ w, s.success k w ∂s.μ
def paid : ℝ := ⨆ k, ∫ w, s.success k w - s.unpaid k w ∂s.μ
def reads : ℝ := ⨆ k, ∫ w, s.count k w ∂s.μ
def finite : Prop := BddAbove (Set.range fun k => ∫ w, s.count k w ∂s.μ)

theorem entropy_le : s.entropy ≤ 4 := by
  rw [entropy,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  apply (finiteEntropy_le_log_card _ (fun _ => measureReal_nonneg)
    (dist_sum s.label s.fibers)).trans
  have hc : 0 < (Fintype.card (Root X.stage s.j) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hb : (Fintype.card (Root X.stage s.j) : ℝ) ≤ (2:ℝ)^4 := by
    rw [show (2:ℝ)^4 = 16 by norm_num]
    exact_mod_cast root_card X.stage s.j s.width
  have h := Real.log_le_log hc hb
  rw [Real.log_pow] at h
  rw [show ((4:ℕ):ℝ) = 4 by norm_num] at h
  exact h

theorem error_nn : 0 ≤ s.error := by
  apply sub_nonneg.mpr
  apply ciSup_le
  intro k
  have h := integral_mono (s.success_int k) (integrable_const 1) (s.success_le k)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem paid_bdd : BddAbove (Set.range fun k => ∫ w, s.success k w - s.unpaid k w ∂s.μ) := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  have h := integral_mono ((s.success_int k).sub (s.unpaid_int k))
    (integrable_const 1) (fun w => (sub_le_self _ (s.unpaid_nn k w)).trans (s.success_le k w))
  simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using h

theorem paid_nn : 0 ≤ s.paid :=
  (integral_nonneg (μ := s.μ) (f := fun w => s.success 0 w - s.unpaid 0 w)
    (fun w => sub_nonneg.mpr (s.unpaid_le 0 w))).trans (le_ciSup s.paid_bdd 0)

theorem reads_nn (hf : s.finite) : 0 ≤ s.reads :=
  (integral_nonneg (μ := s.μ) (s.count_nn 0)).trans (le_ciSup hf 0)

theorem realized (hf : s.finite) :
    Reached X s.a s.j s.H s.o s.x s.z s.μ s.entropy s.paid s.error s.reads := by
  refine ⟨s.entry,s.width,s.past,s.fibers,?_,s.success_int,s.unpaid_int,s.count_int,
    ?_,fun k => le_ciSup s.paid_bdd k,fun k => le_ciSup hf k⟩
  · unfold entropy label
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  · unfold error success
    rw [sub_sub_cancel]

theorem local_bound (hf : s.finite) (hh : 1/2 ≤ s.entropy)
    (hs : s.paid + s.error ≤ (1/1024)/2) :
    0 < s.error ∧ Real.log ((1/1024) / (2*s.error)) / (32 * Real.log 7) ≤ s.reads :=
  posterior X s.a s.j s.H s.o s.x s.z (s.realized hf)
    hh hs s.paid_nn s.error_nn (s.reads_nn hf)

end Slice

end ViewTest

end
end PaperMath.Bridge
