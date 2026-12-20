module

public import PaperMath.Common.BCHExecution
public import PaperMath.Common.BCHAsymptotic
public import PaperMath.Common.CoordinateRecord

/-! Equal ranks on the same sensors, prices, risk and block schedule.
The coordinate side uses the direct I.1 proof, independent of 3.1. -/
@[expose] public section
namespace PaperMath.BCH
noncomputable section
open Masked Fees FixedLesson LinearStageExecution CoordinateRecord
open scoped Classical
variable {r m : ℕ} {γ : ℝ} {κ : Type*}

def coordConstant : ℝ := 7 / (64 * Real.log 7)

theorem coord_pos : 0 < coordConstant := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  unfold coordConstant
  positivity

section Majority
variable {ι ρ : Type*} [Fintype ι]
local instance (s : ι → Fin m) (j : Fin m) : DecidableEq (BoundedBlock.Block s j) :=
  Classical.decEq _

def MajorityValid (W : Workflow ι ρ m) : Prop :=
  let n := BoundedBlock.samples (Fintype.card ι) W.δ
  (∀ u : BoundedBlock.Record W.stage n,
    (BoundedBlock.calls W.stage n u : ℝ) ≤ 56 * Fintype.card ι * W.L) ∧
  ∀ x : ι → ZMod 2, FiniteStageChain.expect (BoundedBlock.blockLaw W.stage W.p x n)
    (fun s => if FiniteStageChain.failed (BoundedBlock.feedback W.stage x n) s then 1 else 0)
      ≤ W.δ

set_option maxHeartbeats 800000 in
theorem majority_valid (W : Workflow ι ρ m)
    (hl : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) (hp : W.Matched) :
    MajorityValid W ∧
      worst (majorityProfile W.stage W.p W.δ W.w) ≤ 112 * W.γ * Fintype.card ι := by
  have ha := BoundedBlock.appendix_B6_upper W.stage W.p
    (fun i => by linarith [(W.noise i).1]) (fun i => (W.noise i).2)
    W.large W.δpos hl W.wpos.le hp.2
  exact ⟨⟨ha.2.1,fun x => (ha.2.2 x).2.2.1⟩,
    majority_worst W.stage W.p W.noise W.large W.δpos hl W.wpos hp.2⟩

end Majority

namespace Setup
variable (B : Setup m r γ) {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}

abbrev coordJob (B : Setup m r γ) (H : Matrix κ (Fin r) (ZMod 2)) :=
  B.job H (0 : Mask m r κ)

theorem coordinate_branch (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2 * S.card ≤ r) :
    GeometricConfidenceBranch (Fintype.card (Pos m r)) (B.coordJob H).phi
      (B.coordJob H).proposal (B.coordJob H).residual (B.coordJob H).L := by
  apply B.branch
  have h1 : (B.coordJob H).phi ≤ (Fintype.card (Pos m r):ℝ) :=
    workflowPhi_le_card _ _
  rw [card,Nat.cast_mul] at h1
  have h2 : (B.coordJob H).residual = (m:ℝ) * ((r-S.card:ℕ):ℝ) := unmasked_residual he
  have h3 : (r:ℝ) ≤ 2 * ((r-S.card:ℕ):ℝ) := by exact_mod_cast (by omega : r ≤ 2*(r-S.card))
  have h4 : 0 ≤ L m r :=
    (mul_nonneg (by norm_num) (scale_nonneg _ _)).trans (appendix_F42 m B.pos).1
  change (B.coordJob H).phi ≤ L m r + 2 * (B.coordJob H).residual
  rw [h2]
  linarith only [h1,h4,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)]

theorem coordinate_direct (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2 * S.card ≤ r) (f : Profile (Pos m r)) (b : Bool)
    (T : (B.coordJob H).Presentation f b) :
    coordConstant * γ * ((m:ℝ)*r) ≤ worst f := by
  have h := T.coordinate_lower (repeated_reads he)
    (small_risk B.blocks B.pos) (B.matched_job H 0).1
  change 7 * γ / (32 * Real.log 7) * ((Fintype.card (Pos m r) -
    (repeated m S).card : ℕ):ℝ) ≤ worst f at h
  rw [card,repeated_card,← Nat.mul_sub,Nat.cast_mul] at h
  apply le_trans _ h
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have ht : (r:ℝ) ≤ 2 * ((r-S.card:ℕ):ℝ) := by exact_mod_cast (by omega : r ≤ 2*(r-S.card))
  unfold coordConstant
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht
    (mul_nonneg B.positive.le (Nat.cast_nonneg m))]

theorem coordinate_upper (H : Matrix κ (Fin r) (ZMod 2)) :
    let W := B.coordJob H
    MajorityValid W ∧
    worst (majorityProfile W.stage W.p W.δ W.w) ≤ 112 * γ * ((m:ℝ)*r) := by
  have hu := majority_valid (B.coordJob H) (B.log_job H 0) (B.matched_job H 0)
  rw [card,Nat.cast_mul] at hu
  exact hu

theorem coordinate_infimum (he : rowSpace H = coordinateSpace (S : Set (Fin r)))
    (hh : 2 * S.card ≤ r) (D : Classes (Pos m r)) (hd : (B.coordJob H).Presented D)
    (hq : let W := B.coordJob H; majorityProfile W.stage W.p W.δ W.w ∈ D.linear) :
    coordConstant * γ * ((m:ℝ)*r) ≤ D.ad ∧ D.ad ≤ D.pre ∧ D.pre ≤ D.lin ∧
      D.lin ≤ 112 * γ * ((m:ℝ)*r) := by
  let W := B.coordJob H
  let Q := majorityProfile W.stage W.p W.δ W.w
  have hQ : Q ∈ D.linear := hq
  have hl (f) (hf : f ∈ D.ongoing) : coordConstant * γ * ((m:ℝ)*r) ≤ worst f := by
    obtain ⟨Z⟩ := hd.ongoing f hf
    exact B.coordinate_direct he hh f _ Z
  obtain ⟨ha,hb⟩ := D.equation_22 hl ⟨Q,hQ⟩
  exact ⟨lower ⟨Q,D.initial_ongoing (D.linear_initial hQ)⟩ hl,ha,hb,
    (upper (fun f hf => hl f (D.initial_ongoing (D.linear_initial hf))) hQ).trans
      (B.coordinate_upper H).2⟩

end Setup
end
end PaperMath.BCH
