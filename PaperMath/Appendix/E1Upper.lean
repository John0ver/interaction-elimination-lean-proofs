module

public import PaperMath.Common.LinearStageRecord
public import PaperMath.Appendix.D2

/-! The upper direction of Proposition E.1 (final PDF, physical pages 41–42).
The fixed public matrix and its prescribed linear labels are constructed here.
The separate lower direction of E.1 is not asserted in this module. -/
@[expose] public section
namespace PaperMath
namespace E1Upper
noncomputable section
open scoped Classical
open LinearStageExecution
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance e1StateDecidableEq : DecidableEq (ι → ZMod 2) := Classical.decEq _
local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (BoundedBlock.Block stage j) :=
  Classical.decEq _

theorem objective_sum (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    ((∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) : ℝ) +
      (∑ j, stageTau A stage j) = workflowG A stage := by
  simp only [Nat.cast_sum, ← Finset.sum_add_distrib]
  rfl

theorem sum_dimensions_le (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    ((∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) : ℝ) ≤ workflowG A stage := by
  have h := objective_sum A stage
  have ht : 0 ≤ ∑ j, stageTau A stage j := Finset.sum_nonneg (fun j _ => tau_nonneg _ _)
  linarith

theorem sum_tau_le (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    (∑ j, stageTau A stage j) ≤ workflowG A stage := by
  have h := objective_sum A stage
  have hb : (0 : ℝ) ≤ (∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) := Nat.cast_nonneg _
  linarith

theorem phi_le_workflowG (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    workflowPhi A stage ≤ workflowG A stage :=
  Finset.sum_le_sum (fun _j _ => geometricF_le_geometricG _)

theorem sum_stage_bounds (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (delta : ℝ) (hR : 1 ≤ Fintype.card ι) :
    (∑ j, Bound A stage delta j) = (2 ^ 34 : ℝ) *
      (Real.log (1 / delta) * (∑ j, stageTau A stage j) + RankSums.P (stageWidth stage) +
        Real.log (1 / delta) / (Fintype.card ι : ℝ) ^ 2) := by
  have hR0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hwidth : (∑ j, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    rw [← Nat.cast_sum, stageWidth_sum]
  unfold Bound FiniteCellExecution.callBound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hwidth]
  change (2 ^ 34 : ℝ) * ((_ * _) + RankSums.P (stageWidth stage) + _) = _
  congr 1
  field_simp [hR0]

structure FixedLinearProcedure (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (delta w gamma : ℝ) where
  bits : Fin m → ℕ
  matrix : Matrix (Σ j, Fin (bits j)) ι (ZMod 2)
  matrix_independent : LinearIndependent (ZMod 2) matrix.row
  matrix_legal : rowSpace matrix ≤ rowSpace A
  matrix_rank : matrix.rank = ∑ j, bits j
  recordMap : (ρ → ZMod 2) →ₗ[ZMod 2] ((Σ j, Fin (bits j)) → ZMod 2)
  record_factorization : ∀ x, recordMap (A.mulVec x) = matrix.mulVec x
  encode : (ρ → ZMod 2) → (∀ j, Fin (bits j) → ZMod 2)
  prescribed : ∀ record j k, encode record j k = recordMap record ⟨j, k⟩
  Sample : (∀ j, Fin (bits j) → ZMod 2) → Type u
  [sampleFintype : ∀ label, Fintype (Sample label)]
  law : (x : ι → ZMod 2) → Sample (encode (A.mulVec x)) → ℝ
  output : ∀ label, Sample label → (ι → ZMod 2)
  calls : ∀ label, Sample label → ℕ
  failed : ∀ label, Sample label → Prop
  cap : (∀ j, Fin (bits j) → ZMod 2) → ℕ
  calls_cap : ∀ label s, calls label s ≤ cap label
  law_nonneg : ∀ x s, 0 ≤ law x s
  law_sum : ∀ x, ∑ s, law x s = 1
  bit_bound : ((∑ j, bits j : ℕ) : ℝ) ≤ workflowG A stage
  chain_risk : ∀ x, (∑ s, law x s * if failed (encode (A.mulVec x)) s then 1 else 0) ≤ delta
  output_risk : ∀ x, (∑ s, law x s * if output (encode (A.mulVec x)) s = x then 0 else 1) ≤ delta
  expected_fee : ∀ x, (∑ s, law x s *
    (gamma * ((∑ j, bits j : ℕ) : ℝ) + w * (calls (encode (A.mulVec x)) s : ℝ))) ≤
      D2.feeConstant * gamma * workflowG A stage

attribute [instance] FixedLinearProcedure.sampleFintype

theorem FixedLinearProcedure.uniform_cap {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m}
    {delta w gamma : ℝ} (P : FixedLinearProcedure A stage delta w gamma) :
    ∃ cap : ℕ, ∀ label s, P.calls label s ≤ cap := by
  refine ⟨∑ label, P.cap label, ?_⟩
  intro label s
  exact (P.calls_cap label s).trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ label))

theorem geometric_procedure (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : w * Real.log (1 / delta) ≤ 2 * gamma)
    (hbranch : GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
      (RankSums.P (stageWidth stage)) (workflowTker A stage) (Real.log (1 / delta))) :
    Nonempty (FixedLinearProcedure A stage delta w gamma) := by
  have hR1 : 1 ≤ Fintype.card ι := by omega
  obtain ⟨hm, hmR⟩ := D2.block_count_bounds stage hr hR1
  have hphi := D2.one_le_workflowPhi A stage hr hm
  have hG := hphi.trans (phi_le_workflowG A stage)
  have hL := (le_max_left _ _).trans hbranch.1
  have hlog0 : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (Fintype.card ι)))
  have hL0 : 0 ≤ Real.log (1 / delta) := hlog0.trans hL
  have hP : RankSums.P (stageWidth stage) ≤ 16 * Real.log (1 / delta) * workflowG A stage := by
    have hdiv := (le_max_right _ _).trans hbranch.1
    have hmul := (div_le_iff₀ (by linarith : 0 < 16 * workflowPhi A stage)).mp hdiv
    have hfg := mul_le_mul_of_nonneg_left (phi_le_workflowG A stage) hL0
    nlinarith
  obtain ⟨P⟩ := LinearStageExecution.exists_plan A stage hR hm hmR p hp hd hL
  refine ⟨{ bits := fun j => Module.finrank (ZMod 2) (selectedV A stage j)
            matrix := P.lesson.matrix
            matrix_independent := P.lesson.matrix_independent
            matrix_legal := P.lesson.matrix_legal
            matrix_rank := P.lesson.matrix_rank
            recordMap := P.lesson.recordMap
            record_factorization := P.lesson.record_factorization
            encode := P.encode
            prescribed := fun _ _ _ => rfl
            Sample := P.Record
            sampleFintype := fun _ => inferInstance
            law := fun x => P.recordLaw (P.encode (A.mulVec x)) x
            output := P.recordOutput
            calls := P.recordCalls
            failed := P.recordFailure
            cap := fun label => Classical.choose (P.record_cap label)
            calls_cap := fun label => Classical.choose_spec (P.record_cap label)
            law_nonneg := fun x => P.recordLaw_nonneg _ x
            law_sum := fun x => P.recordLaw_sum _ x
            bit_bound := sum_dimensions_le A stage
            chain_risk := P.record_risk hm
            output_risk := P.record_output_risk hm
            expected_fee := ?_ }⟩
  intro x
  have he := mul_le_mul_of_nonneg_left (P.record_expected_calls x) hw
  have hb := mul_le_mul_of_nonneg_left (sum_dimensions_le A stage) hg
  have hscalar := D2Fee.geometric_branch hR1 hG hP hw hg hprice
  rw [sum_stage_bounds A stage delta hR1] at he
  have ht := mul_le_mul_of_nonneg_left (sum_tau_le A stage) hL0
  have hLG : 0 ≤ Real.log (1 / delta) * workflowG A stage := mul_nonneg hL0 (by linarith)
  have hcost : w * ((2 ^ 34 : ℝ) * (Real.log (1 / delta) * (∑ j, stageTau A stage j) +
      RankSums.P (stageWidth stage) + Real.log (1 / delta) / (Fintype.card ι : ℝ) ^ 2)) ≤
      (2 ^ 34 : ℝ) * w * (2 * Real.log (1 / delta) * workflowG A stage +
        RankSums.P (stageWidth stage) + Real.log (1 / delta) / (Fintype.card ι : ℝ) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (2 ^ 34 : ℝ) * w by positivity)
    nlinarith
  have heq : (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
      (gamma * ((∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) : ℝ) +
        w * (P.recordCalls (P.encode (A.mulVec x)) s : ℝ))) =
      gamma * ((∑ j, Module.finrank (ZMod 2) (selectedV A stage j) : ℕ) : ℝ) +
        w * (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
          (P.recordCalls (P.encode (A.mulVec x)) s : ℝ)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.recordLaw_sum, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq]
  change _ ≤ (10 + 38 * 2 ^ 34 : ℝ) * gamma * workflowG A stage
  nlinarith [mul_nonneg hg (show 0 ≤ workflowG A stage by linarith)]

theorem bounded_procedure (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hk : ∀ j, stageWidth stage j ≤ 4)
    (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : w * Real.log (1 / delta) ≤ 2 * gamma)
    (hL : 8 * Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Nonempty (FixedLinearProcedure A stage delta w gamma) := by
  have hp0 (i : ι) : 0 ≤ p i := by linarith [(hp i).1]
  have hp' (i : ι) : p i ≤ 3 / 8 := (hp i).2
  have hB := BoundedBlock.appendix_B6_upper stage p hp0 hp' hR hd hL hw hprice
  dsimp only at hB
  have hG := (D2.one_le_workflowPhi A stage hr
    (D2.block_count_bounds stage hr (by omega : 1 ≤ Fintype.card ι)).1).trans (phi_le_workflowG A stage)
  refine ⟨{ bits := fun _ => 0
            matrix := 0
            matrix_independent := ?_
            matrix_legal := ?_
            matrix_rank := by simp
            recordMap := 0
            record_factorization := fun _ => by simp
            encode := fun _ _ => 0
            prescribed := fun _ _ _ => rfl
            Sample := fun _ => BoundedBlock.Record stage (BoundedBlock.samples (Fintype.card ι) delta)
            sampleFintype := fun _ => inferInstance
            law := fun x => BoundedBlock.law stage p x _
            output := fun _ => BoundedBlock.output stage _
            calls := fun _ => BoundedBlock.calls stage _
            failed := fun _ r => ∃ j, r.2 j = false
            cap := fun _ => Fintype.card ι * BoundedBlock.samples (Fintype.card ι) delta
            calls_cap := fun _ => hB.1
            law_nonneg := fun x => (hB.2.2 x).1
            law_sum := fun x => (hB.2.2 x).2.1
            bit_bound := by simp only [Finset.sum_const_zero, Nat.cast_zero]; linarith
            chain_risk := ?_
            output_risk := ?_
            expected_fee := ?_ }⟩
  · rw [Fintype.linearIndependent_iff]
    intro a _ i
    exact Fin.elim0 i.2
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i.2
  · intro x
    have h := BoundedBlock.appendix_B6_record_chain_risk stage p hp0 hp' hR hd hL x
    dsimp only at h
    apply le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> rfl
  · intro x
    apply le_trans (le_of_eq ?_) (hB.2.2 x).2.2.2.1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> rfl
  · intro x
    simp only [Finset.sum_const_zero, Nat.cast_zero, mul_zero, zero_add]
    have hRG : (Fintype.card ι : ℝ) ≤ 4 * workflowG A stage :=
      (D2.bounded_width_geometry A stage hr hk).trans
        (mul_le_mul_of_nonneg_left (phi_le_workflowG A stage) (by norm_num))
    have hgeom := D2Fee.bounded_block_branch hRG hg
    have hpos : 0 ≤ gamma * workflowG A stage := mul_nonneg hg (by linarith)
    have hlarge : (448 : ℝ) ≤ D2.feeConstant := by norm_num [D2.feeConstant]
    exact (hB.2.2 x).2.2.2.2 |>.trans (hgeom.trans (by nlinarith))

/-- E.1 upper in both branches, with the actual fixed public matrix and its
prescribed labels in the conclusion. No claim about E.1's lower direction. -/
theorem appendix_E1_upper (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : gamma / 2 ≤ w * Real.log (1 / delta) ∧ w * Real.log (1 / delta) ≤ 2 * gamma)
    (hregime : D2.Regime A stage delta) :
    0 < D2.feeConstant ∧ Nonempty (FixedLinearProcedure A stage delta w gamma) := by
  refine ⟨by norm_num [D2.feeConstant], ?_⟩
  rcases hregime with ⟨hk, hL⟩ | hgeo
  · exact bounded_procedure A stage hr hk hR p hp hd hw hg hprice.2 hL
  · exact geometric_procedure A stage hr hR p hp hd hw hg hprice.2 hgeo

end
end E1Upper
end PaperMath
