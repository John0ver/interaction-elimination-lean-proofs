module

public import PaperMath.Common.GeometricStageRecord
public import PaperMath.Common.D2Fee
public import PaperMath.Appendix.B6

/-! Proposition D.2: actual initial-teaching executions in both branches of
the admissible regime. Initial encoders see only the expert record. Submitted
outputs, stopping decisions and paid-call counts see only observed records. -/
@[expose] public section
namespace PaperMath
namespace D2
noncomputable section
open scoped Classical
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance d2StateDecidableEq : DecidableEq (ι → ZMod 2) := Classical.decEq _
local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (BoundedBlock.Block stage j) :=
  Classical.decEq _

def feeConstant : ℝ := 10 + 38 * 2 ^ 34

/-- The two confidence branches of (2.8); the price window is stated separately. -/
def Regime (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (delta : ℝ) : Prop :=
  ((∀ j, stageWidth stage j ≤ 4) ∧
    8 * Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta)) ∨
  GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
    (RankSums.P (stageWidth stage)) (workflowTker A stage) (Real.log (1 / delta))

/-- A finite initial-teaching protocol. Its message consists of one public
bitstring per block. Truth parametrizes the observation law, not the encoder,
output, failure indicator or paid-call function. -/
structure InitialProcedure (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (delta w gamma : ℝ) where
  bits : Fin m → ℕ
  encode : (ρ → ZMod 2) → (∀ j, Fin (bits j) → ZMod 2)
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
  bit_bound : ((∑ j, bits j : ℕ) : ℝ) ≤ 10 * workflowPhi A stage
  chain_risk : ∀ x, (∑ s, law x s * if failed (encode (A.mulVec x)) s then 1 else 0) ≤ delta
  output_risk : ∀ x, (∑ s, law x s * if output (encode (A.mulVec x)) s = x then 0 else 1) ≤ delta
  expected_fee : ∀ x, (∑ s, law x s *
    (gamma * ((∑ j, bits j : ℕ) : ℝ) + w * (calls (encode (A.mulVec x)) s : ℝ))) ≤
      feeConstant * gamma * workflowPhi A stage

attribute [instance] InitialProcedure.sampleFintype

/-- A single finite bound works for every possible initial message. -/
theorem InitialProcedure.uniform_cap {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m}
    {delta w gamma : ℝ} (P : InitialProcedure A stage delta w gamma) :
    ∃ cap : ℕ, ∀ label s, P.calls label s ≤ cap := by
  refine ⟨∑ label, P.cap label, ?_⟩
  intro label s
  exact (P.calls_cap label s).trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ label))

theorem block_count_bounds (stage : ι → Fin m) (hr : ∀ j, 1 ≤ stageWidth stage j)
    (hR : 1 ≤ Fintype.card ι) : 1 ≤ m ∧ m ≤ Fintype.card ι := by
  have hmR : m ≤ Fintype.card ι := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hr j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, stageWidth_sum] using h
  refine ⟨?_, hmR⟩
  by_contra hm
  have hm0 : m = 0 := by omega
  subst m
  have hsum := stageWidth_sum stage
  simp at hsum
  omega

theorem one_le_workflowPhi (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hm : 1 ≤ m) : 1 ≤ workflowPhi A stage := by
  let j : Fin m := ⟨0, by omega⟩
  exact (one_le_geometricF (stageKnowledge (rowSpace A) stage j.val) (hr j)).trans
    (Finset.single_le_sum (f := fun k : Fin m => geometricF (stageKnowledge (rowSpace A) stage k.val))
      (fun k _ => geometricF_nonneg _) (Finset.mem_univ j))

theorem bounded_width_geometry (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hk : ∀ j, stageWidth stage j ≤ 4) :
    (Fintype.card ι : ℝ) ≤ 4 * workflowPhi A stage := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show (stageWidth stage j : ℝ) ≤ 4 * geometricF (stageKnowledge (rowSpace A) stage j.val) by
      have h1 := one_le_geometricF (stageKnowledge (rowSpace A) stage j.val) (hr j)
      have h4 : (stageWidth stage j : ℝ) ≤ 4 := by exact_mod_cast hk j
      linarith)
  simpa only [← Nat.cast_sum, stageWidth_sum, ← Finset.mul_sum, workflowPhi] using hsum

/-- The proposal-fee inequality (D.5), for the actual workflow quantities. -/
theorem proposal_fee_bound (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hm : 1 ≤ m) {L w gamma : ℝ}
    (hw : 0 ≤ w) (hprice : w * L ≤ 2 * gamma)
    (hbranch : GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
      (RankSums.P (stageWidth stage)) (workflowTker A stage) L) :
    w * RankSums.P (stageWidth stage) ≤ 32 * gamma * workflowPhi A stage := by
  have hphi := one_le_workflowPhi A stage hr hm
  have hdiv := (le_max_right _ _).trans hbranch.1
  have hP := (div_le_iff₀ (by linarith : 0 < 16 * workflowPhi A stage)).mp hdiv
  have hmP := mul_le_mul_of_nonneg_left hP hw
  have hmp := mul_le_mul_of_nonneg_right hprice (show 0 ≤ workflowPhi A stage by linarith)
  nlinarith

/-- The actual expected fallback term is bounded before being absorbed. -/
theorem fallback_fee_bound {R : ℕ} (hR : 1 ≤ R) {L w gamma : ℝ}
    (hprice : w * L ≤ 2 * gamma) :
    w * (L * (R : ℝ) / (R : ℝ) ^ 3) ≤ 2 * gamma / (R : ℝ) ^ 2 := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  calc
    _ = (w * L) / (R : ℝ) ^ 2 := by field_simp [hR0]
    _ ≤ _ := div_le_div_of_nonneg_right hprice (sq_nonneg _)

theorem sum_stage_bounds (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (delta : ℝ) (hR : 1 ≤ Fintype.card ι) :
    (∑ j, GeometricStageExecution.Bound A stage delta j) =
      (2 ^ 34 : ℝ) * (2 * Real.log (1 / delta) * workflowPhi A stage +
        RankSums.P (stageWidth stage) + Real.log (1 / delta) / (Fintype.card ι : ℝ) ^ 2) := by
  have hR0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hw : (∑ j, (stageWidth stage j : ℝ)) = (Fintype.card ι : ℝ) := by
    rw [← Nat.cast_sum, stageWidth_sum]
  unfold GeometricStageExecution.Bound FiniteCellExecution.callBound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  have hc : (∑ j : Fin m, 2 * geometricF (stageKnowledge (rowSpace A) stage j.val) * Real.log (1 / delta)) =
      2 * Real.log (1 / delta) * workflowPhi A stage := by
    rw [workflowPhi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hc, ← Finset.sum_div, ← Finset.sum_mul, hw]
  change _ + RankSums.P (stageWidth stage) + _ = _
  congr 1
  field_simp [hR0]

theorem geometric_initial_procedure (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : w * Real.log (1 / delta) ≤ 2 * gamma)
    (hbranch : GeometricConfidenceBranch (Fintype.card ι) (workflowPhi A stage)
      (RankSums.P (stageWidth stage)) (workflowTker A stage) (Real.log (1 / delta))) :
    Nonempty (InitialProcedure A stage delta w gamma) := by
  have hR1 : 1 ≤ Fintype.card ι := by omega
  obtain ⟨hm, hmR⟩ := block_count_bounds stage hr hR1
  have hphi := one_le_workflowPhi A stage hr hm
  have hL := (le_max_left _ _).trans hbranch.1
  have hP : RankSums.P (stageWidth stage) ≤ 16 * Real.log (1 / delta) * workflowPhi A stage := by
    have hdiv := (le_max_right _ _).trans hbranch.1
    have hpos : 0 < 16 * workflowPhi A stage := by linarith
    have hmul := (div_le_iff₀ hpos).mp hdiv
    nlinarith
  obtain ⟨P⟩ := GeometricStageExecution.exists_plan A stage hr hR hm hmR p hp hd hL
  refine ⟨{ bits := fun j => (P.lesson j).bits
            encode := P.encode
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
            bit_bound := P.total_bits
            chain_risk := P.record_risk hm
            output_risk := P.record_output_risk hm
            expected_fee := ?_ }⟩
  intro x
  have he := mul_le_mul_of_nonneg_left (P.record_expected_calls x) hw
  have hb := mul_le_mul_of_nonneg_left P.total_bits hg
  have hscalar := D2Fee.geometric_branch hR1 hphi hP hw hg hprice
  rw [sum_stage_bounds A stage delta hR1] at he
  have heq : (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
      (gamma * ((∑ j, (P.lesson j).bits : ℕ) : ℝ) +
        w * (P.recordCalls (P.encode (A.mulVec x)) s : ℝ))) =
      gamma * ((∑ j, (P.lesson j).bits : ℕ) : ℝ) +
        w * (∑ s, P.recordLaw (P.encode (A.mulVec x)) x s *
          (P.recordCalls (P.encode (A.mulVec x)) s : ℝ)) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.recordLaw_sum, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq]
  change _ ≤ (10 + 38 * 2 ^ 34 : ℝ) * gamma * workflowPhi A stage
  nlinarith

theorem bounded_initial_procedure (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hk : ∀ j, stageWidth stage j ≤ 4)
    (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : w * Real.log (1 / delta) ≤ 2 * gamma)
    (hL : 8 * Real.log ((Fintype.card ι : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Nonempty (InitialProcedure A stage delta w gamma) := by
  have hp0 (i : ι) : 0 ≤ p i := by linarith [(hp i).1]
  have hp' (i : ι) : p i ≤ 3 / 8 := (hp i).2
  have hB := BoundedBlock.appendix_B6_upper stage p hp0 hp' hR hd hL hw hprice
  dsimp only at hB
  have hphi := one_le_workflowPhi A stage hr
    (block_count_bounds stage hr (by omega : 1 ≤ Fintype.card ι)).1
  refine ⟨{ bits := fun _ => 0
            encode := fun _ _ => 0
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
    have hgeom := D2Fee.bounded_block_branch (bounded_width_geometry A stage hr hk) hg
    have hpos : 0 ≤ gamma * workflowPhi A stage := mul_nonneg hg (by linarith)
    have hlarge : (448 : ℝ) ≤ feeConstant := by norm_num [feeConstant]
    exact (hB.2.2 x).2.2.2.2 |>.trans (hgeom.trans (by nlinarith))

/-- Proposition D.2, with one explicit universal constant and the actual
finite protocol supplied in either branch. The price-window lower inequality
is retained from the source regime although only its upper side is needed. -/
theorem appendix_D2 (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {delta w gamma : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (hg : 0 ≤ gamma)
    (hprice : gamma / 2 ≤ w * Real.log (1 / delta) ∧ w * Real.log (1 / delta) ≤ 2 * gamma)
    (hregime : Regime A stage delta) :
    0 < feeConstant ∧ Nonempty (InitialProcedure A stage delta w gamma) := by
  refine ⟨by norm_num [feeConstant], ?_⟩
  rcases hregime with ⟨hk, hL⟩ | hgeo
  · exact bounded_initial_procedure A stage hr hk hR p hp hd hw hg hprice.2 hL
  · exact geometric_initial_procedure A stage hr hR p hp hd hw hg hprice.2 hgeo

end
end D2
end PaperMath
