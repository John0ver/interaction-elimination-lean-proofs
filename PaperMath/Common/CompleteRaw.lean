module

public import PaperMath.Common.CompleteLinear
public import PaperMath.Common.CappedInitialPlan
public import PaperMath.Common.FixedPerformance
public import PaperMath.Common.CorrectionCap

/-! J.24 before any acquisition term has been absorbed. The actual
record costs and the pathwise bounds come from the same finite plans. -/
@[expose] public section
namespace PaperMath.GeometricStageExecution.Plan
noncomputable section
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {stage : ι → Fin m}
  {A : Matrix ρ ι (ZMod 2)} {δ : ℝ}
local instance proofEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

structure Reliable (P : Plan A stage δ) : Prop where
  error : ∀ x, (∑ z, P.recordLaw (P.encode (A.mulVec x)) x z *
    if P.recordFailure (P.encode (A.mulVec x)) z then 1 else 0) ≤ δ
  output : ∀ x, (∑ z, P.recordLaw (P.encode (A.mulVec x)) x z *
    if P.recordOutput (P.encode (A.mulVec x)) z = x then 0 else 1) ≤ δ

theorem reliable (P : Plan A stage δ) (hm : 1 ≤ m) : P.Reliable :=
  ⟨P.record_risk hm,P.record_output_risk hm⟩

end
end PaperMath.GeometricStageExecution.Plan

namespace PaperMath.Complete
noncomputable section
open Fees FixedLesson LinearStageExecution JIsolation
open scoped Classical
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)
local instance stateEq : DecidableEq (Fin R → ZMod 2) := Classical.decEq _

def raw (R : ℕ) (L : ℝ) := R * Real.log ((R:ℝ)+1) / L
abbrev Cover := GeometricStageExecution.Plan W.M W.stage W.δ
abbrev Subspaces := W.Scheme (selectedV W.M W.stage)

def profile (P : Cover W) : Profile (Fin R) := fun x _ => P.meanFee W.w W.γ x

structure RawPerformance (P : Cover W) (Q : Subspaces W) : Prop where
  bits : ((∑ j, (P.lesson j).bits : ℕ):ℝ) ≤ 10*fullF R
  reliable : P.Reliable
  fee : worst (profile W P) ≤ constant * W.γ * (fullF R + raw R W.L)
  cap : ∀ label z, (P.recordCalls label z:ℝ) ≤ Correction.hardCap R W.L
  linear : W.Performance Q (G R + raw R W.L)
  linear_cap : ∀ label z, (Q.recordCalls label z:ℝ) ≤ Correction.hardCap R W.L

theorem raw_cap (hr : 16 ≤ R) {L : ℝ} (hL : Real.log ((R:ℝ)+1) ≤ L) :
    R * C2.observationRate R L ≤ Correction.hardCap R L := by
  have hl : 2 ≤ L := by linarith [(Acquisition.logs hr).1,(Acquisition.logs hr).2.1]
  have h := Correction.hardCap_nonneg hr hl
  unfold Correction.hardCap at *
  linarith only [h,C2.rate_product hr hL]

theorem raw_control (hm : rowSpace W.M = ⊤) (hp : W.Matched)
    (hl : Real.log ((R:ℝ)+1) ≤ W.L) :
    (1 ≤ fullF R + raw R W.L ∧ W.phi ≤ fullF R + raw R W.L ∧
      W.proposal ≤ 16 * W.L * (fullF R + raw R W.L)) ∧
    (1 ≤ G R + raw R W.L ∧ W.Access (G R + raw R W.L) ∧
      W.psi ≤ 4 * (G R + raw R W.L)) := by
  have hr : 16 ≤ R := by simpa using W.large
  have hL : 0 < W.L := by linarith [(Acquisition.logs hr).1,(Acquisition.logs hr).2.1]
  have hlog : Real.log ((Fintype.card (Fin R):ℝ)+1) ≤ W.L := by simpa using hl
  have hf : W.phi = fullF R := Acquisition.full_geometry W hm
  have hg : W.psi = G R := by rw [Workflow.psi,OneBlock.psi,hm]
  have hf1 : 1 ≤ fullF R := (Acquisition.geometry (R := R) (by omega)).1
  have hg1 : 1 ≤ G R := hf1.trans (geometricF_le_geometricG _)
  have hraw : 0 ≤ raw R W.L :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by simp))) hL.le
  have hraw' : W.proposal = W.L * raw R W.L := by
    rw [Workflow.proposal,OneBlock.acq,Fintype.card_fin,raw,mul_div_cancel₀ _ hL.ne']
  have hpre : W.proposal ≤ 16 * W.L * (fullF R + raw R W.L) := by
    rw [hraw']
    linarith only [mul_nonneg hL.le hraw,mul_nonneg hL.le (zero_le_one.trans hf1)]
  have hlin : W.proposal ≤ 64 * W.L * (G R + raw R W.L) := by
    rw [hraw']
    linarith only [mul_nonneg hL.le hraw,mul_nonneg hL.le (zero_le_one.trans hg1)]
  exact ⟨⟨hf1.trans (le_add_of_nonneg_right hraw),
    hf.le.trans (le_add_of_nonneg_right hraw),hpre⟩,
    hg1.trans (le_add_of_nonneg_right hraw),⟨hlog,hp,hlin⟩,
    hg.le.trans (by linarith only [hg1,hraw])⟩

theorem raw_linear (ht : 1 ≤ G R + raw R W.L) (ha : W.Access (G R + raw R W.L))
    (hb : W.psi ≤ 4 * (G R + raw R W.L)) :
    ∃ Q : Subspaces W, W.Performance Q (G R + raw R W.L) := by
  have hv : ∀ j, selectedV W.M W.stage j ≤ space W.M W.stage j :=
    fun _ => (optimalSubspace_spec _).1
  exact W.build_lesson ht ha _ hv hb

theorem cover_fee (P : Cover W) {T : ℝ} (hL : 0 < W.L) (hp : W.Matched)
    (ht : 1 ≤ T) (hf : W.phi ≤ T) (ha : W.proposal ≤ 16 * W.L * T) :
    worst (profile W P) ≤ constant * W.γ * T := by
  have hr : 1 ≤ Fintype.card (Fin R) := le_trans (by decide) W.large
  apply (Fees.worst_le _).mpr
  intro x _
  have h := P.raw_fee hr W.wpos.le W.γpos.le hL.le hp.2 ht hf ha x
  have hconst : (10 + 38*2^34:ℝ) ≤ constant := by norm_num [constant]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst W.γpos.le)
    (zero_le_one.trans ht))

theorem appendix_J24 (hm : rowSpace W.M = ⊤) (hp : W.Matched)
    (hl : Real.log ((R:ℝ)+1) ≤ W.L) :
    ∃ (P : Cover W) (Q : Subspaces W), RawPerformance W P Q := by
  obtain ⟨⟨ht,hf,ha⟩,hu,hacc,hb⟩ := raw_control W hm hp hl
  have hr : 16 ≤ R := by simpa using W.large
  have h1 : 1 ≤ Fintype.card (Fin R) := le_trans (by decide) W.large
  have hL : 0 < W.L := by linarith [(Acquisition.logs hr).1,(Acquisition.logs hr).2.1]
  obtain ⟨Q,hq⟩ := raw_linear W hu hacc hb
  obtain ⟨P,hc⟩ := GeometricStageExecution.capped_plan W.M W.stage W.nonempty W.large
    le_rfl h1 W.p W.noise W.δpos hacc.1
  have hcap : Fintype.card (Fin R) * C2.observationRate (Fintype.card (Fin R)) W.L ≤
      Correction.hardCap R W.L := by simpa only [Fintype.card_fin] using raw_cap hr hl
  have hb' : ((∑ j, (P.lesson j).bits : ℕ):ℝ) ≤ 10*fullF R :=
    P.total_bits.trans_eq (congrArg (fun u : ℝ => 10*u) (Acquisition.full_geometry W hm))
  exact ⟨P,Q,hb',P.reliable le_rfl,cover_fee W P hL hp ht hf ha,
    fun l z => (hc l z).trans hcap,hq,fun l z => (hq.cap l z).trans hcap⟩

end
end PaperMath.Complete
