module

public import PaperMath.Common.BridgeLimitedFull

/-! J.24 on the original infima for all L ≥ log (R+1), without using the main theorem or a converse. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation MeasureTheory FixedLesson Design
variable {R t h : ℕ} {ρ : Type*}

namespace Full

variable (W : Workflow (Fin R) ρ 1)

/-- Boundedness below for the infima follows directly from the integral. -/
theorem worst_nonnegative (f : Profile (Fin R)) (hf : f ∈ (classes W).ongoing) :
    0 ≤ worst f := by
  obtain ⟨P⟩ := hf
  apply le_trans _ (le_worst f 0 false)
  rw [← P.actual false 0]
  apply integral_nonneg
  intro z
  unfold Experiment.Ledger.fee
  exact add_nonneg (mul_nonneg W.γpos.le (Nat.cast_nonneg _))
    (mul_nonneg W.wpos.le (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))

/-- Only the upper price condition enters either construction in J.24. -/
theorem raw_witnesses (hm : rowSpace W.M = ⊤) (hp : W.w * W.L ≤ 2*W.γ)
    (hl : Real.log ((R:ℝ)+1) ≤ W.L) :
    let T := Limited.family W (hardCap R W.L)
    (∃ f ∈ T.initial, worst f ≤ D2.feeConstant * W.γ * (fullF R + raw R W.L)) ∧
    (∃ g ∈ T.linear, worst g ≤ D2.feeConstant * W.γ * (G R + raw R W.L)) := by
  intro T
  have hr : 16 ≤ R := by simpa using W.large
  have hlog : Real.log ((Fintype.card (Fin R):ℝ)+1) ≤ W.L := by simpa using hl
  have hL : 0 < W.L := by linarith [(Acquisition.logs hr).1,(Acquisition.logs hr).2.1]
  have hf : 1 ≤ fullF R := (Acquisition.geometry (R := R) (by omega)).1
  have hg : 1 ≤ G R := hf.trans (geometricF_le_geometricG _)
  have hx : 0 ≤ raw R W.L :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp))) hL.le
  have hprop : proposal W = W.L * raw R W.L := by
    change W.proposal = _
    rw [Workflow.proposal,OneBlock.acq,Fintype.card_fin,raw,mul_div_cancel₀ _ hL.ne']
  have hbound (a : ℝ) (h : 1 ≤ a) : proposal W ≤ 16 * W.L * (a + raw R W.L) := by
    rw [hprop]
    linarith only [mul_nonneg hL.le hx,mul_nonneg hL.le (zero_le_one.trans h)]
  have hphi : W.phi = fullF R := Acquisition.full_geometry W hm
  have hpsi : W.psi = G R := by rw [Workflow.psi,OneBlock.psi,hm]
  obtain ⟨f,hf',hf''⟩ := Limited.initial_upper W hlog hp
    (hf.trans (le_add_of_nonneg_right hx)) (hphi.le.trans (le_add_of_nonneg_right hx)) (hbound _ hf)
  obtain ⟨g,hg',hg''⟩ := Limited.linear_upper W hlog hp
    (hg.trans (le_add_of_nonneg_right hx)) (hpsi.le.trans (le_add_of_nonneg_right hx)) (hbound _ hg)
  have hb : allowance W ≤ hardCap R W.L := by
    simpa only [Fintype.card_fin] using Limited.product_bound W hlog
  obtain ⟨hi,hk⟩ := Limited.mono W hb
  exact ⟨⟨f,hi hf',(worst_le f).mpr hf''⟩,⟨g,hk hg',(worst_le g).mpr hg''⟩⟩

theorem appendix_J24_actual (hm : rowSpace W.M = ⊤) (hp : W.w * W.L ≤ 2*W.γ)
    (hl : Real.log ((R:ℝ)+1) ≤ W.L) :
    let S := classes W
    let T := Limited.family W (hardCap R W.L)
    (S.pre ≤ T.pre ∧ T.pre ≤ D2.feeConstant * W.γ * (fullF R + raw R W.L)) ∧
    (S.lin ≤ T.lin ∧ T.lin ≤ D2.feeConstant * W.γ * (G R + raw R W.L)) := by
  intro S T
  obtain ⟨⟨f,hf,hf'⟩,⟨g,hg,hg'⟩⟩ := raw_witnesses W hm hp hl
  obtain ⟨_,hi,hk⟩ := Limited.forget W (hardCap R W.L)
  have ha : ∀ p ∈ S.initial, 0 ≤ worst p := fun p h =>
    worst_nonnegative W p (S.initial_ongoing h)
  have hb : ∀ p ∈ S.linear, 0 ≤ worst p := fun p h => ha p (S.linear_initial h)
  exact ⟨⟨inclusion ha ⟨f,hf⟩ hi,(Fees.upper (fun p h => ha p (hi h)) hf).trans hf'⟩,
    ⟨inclusion hb ⟨g,hg⟩ hk,(Fees.upper (fun p h => hb p (hk h)) hg).trans hg'⟩⟩

end Full

end
end PaperMath.Bridge
