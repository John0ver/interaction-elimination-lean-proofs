module

public import PaperMath.Appendix.A1Matrix
public import PaperMath.Common.GeometricObjectives
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace PaperMath

open scoped Classical

/-- The two expert records (a + z₁, a + z₂), with coordinates (a,z₁,z₂). -/
def maskedMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 1, 0, 1]

def maskedStage : Fin 3 → Fin 2 := ![0, 1, 1]

abbrev maskedFirstIndex := {i : Fin 3 // (maskedStage i).val = 0}
abbrev maskedSecondIndex := {i : Fin 3 // (maskedStage i).val = 1}

def maskedRecord (x : BinaryWord 3) : BinaryWord 2 := maskedMatrix.mulVec x

def maskedCurrent (x : BinaryWord 3) : BinaryWord 2 := ![x 1, x 2]

theorem maskedRecord_formula (x : BinaryWord 3) :
    maskedRecord x = maskedCurrent x + x 0 • (1 : BinaryWord 2) := by
  ext i
  fin_cases i <;> simp [maskedRecord, maskedCurrent, maskedMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, add_comm]
  ring

theorem masked_recover (x : BinaryWord 3) :
    maskedRecord x - x 0 • (1 : BinaryWord 2) = maskedCurrent x := by
  rw [maskedRecord_formula]
  exact add_sub_cancel_right _ _

/-- Every row combination satisfies the parity relation between its coordinates. -/
theorem masked_row_condition {v : BinaryWord 3} (hv : v ∈ rowSpace maskedMatrix) :
    v 0 = v 1 + v 2 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    fin_cases i <;> simp [maskedMatrix, Matrix.row]
  | zero => simp
  | add a b ha hb iha ihb =>
    simp only [Pi.add_apply]
    rw [iha, ihb]
    ring
  | smul c v hv ih =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ih]
    ring

theorem masked_prefix_first : prefixKnowledge (rowSpace maskedMatrix) maskedStage 1 = ⊥ := by
  apply le_antisymm
  · intro v hv
    have h1 : v 1 = 0 := hv.2 1 (by decide)
    have h2 : v 2 = 0 := hv.2 2 (by decide)
    have h0 : v 0 = 0 := by simpa [h1, h2] using masked_row_condition hv.1
    have heq : v = 0 := by
      ext i
      fin_cases i <;> simp_all
    simp [heq]
  · exact bot_le

theorem masked_first_knowledge : stageKnowledge (rowSpace maskedMatrix) maskedStage 0 = ⊥ := by
  unfold stageKnowledge
  rw [show 0 + 1 = 1 from rfl, masked_prefix_first]
  exact Submodule.map_bot _

theorem masked_second_knowledge : stageKnowledge (rowSpace maskedMatrix) maskedStage 1 = ⊤ := by
  apply le_antisymm le_top
  intro v _
  let a := v ⟨1, rfl⟩
  let b := v ⟨2, rfl⟩
  let w := a • maskedMatrix.row 0 + b • maskedMatrix.row 1
  have hw : w ∈ rowSpace maskedMatrix := by
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨w, ?_, ?_⟩
  · change w ∈ prefixKnowledge (rowSpace maskedMatrix) maskedStage 2
    rw [prefixKnowledge_end]
    exact hw
  · funext i
    rcases i with ⟨i, hi⟩
    fin_cases i
    · change (0 : ℕ) = 1 at hi
      omega
    · change a * 1 + b * 0 = v ⟨1, _⟩
      simp [a]
    · change a * 0 + b * 1 = v ⟨2, _⟩
      simp [b]

/-- The two restrictions to z are precisely the standard coordinate rows. -/
theorem masked_current_rows :
    (fun i : Fin 2 => maskedMatrix 0 i.succ) = ![1, 0] ∧
    (fun i : Fin 2 => maskedMatrix 1 i.succ) = ![0, 1] := by
  decide

theorem masked_current_rows_independent :
    LinearIndependent (ZMod 2) (fun j : Fin 2 => fun i : Fin 2 => maskedMatrix j i.succ) := by
  have heq : (fun j : Fin 2 => fun i : Fin 2 => maskedMatrix j i.succ) =
      (fun j : Fin 2 => Pi.single j (1 : ZMod 2)) := by decide
  rw [heq]
  exact Pi.linearIndependent_single_one (Fin 2) (ZMod 2)

theorem masked_block_cardinalities :
    Fintype.card maskedFirstIndex = 1 ∧ Fintype.card maskedSecondIndex = 2 := by decide

/-- Every world has an indistinguishable world in which all three bits differ. -/
theorem masked_indistinguishable : ∀ x : BinaryWord 3,
    ∃ y : BinaryWord 3, maskedRecord y = maskedRecord x ∧ ∀ i, y i ≠ x i := by
  decide

theorem masked_no_coordinate_decoder (i : Fin 3) :
    ¬ ∃ f : BinaryWord 2 → ZMod 2, ∀ x, f (maskedRecord x) = x i := by
  rintro ⟨f, hf⟩
  obtain ⟨y, heq, hdiff⟩ := masked_indistinguishable 0
  exact hdiff i (by rw [← hf y, heq, hf 0])

theorem masked_no_initial_coordinate (i : Fin 3) :
    ¬ ∃ b : ZMod 2, ∀ x : BinaryWord 3, b = x i := by
  rintro ⟨b, hb⟩
  have h0 := hb 0
  have h1 := hb 1
  have : (0 : ZMod 2) = 1 := h0.symm.trans h1
  exact zero_ne_one this

theorem masked_no_current_decoder :
    ¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x, f (maskedRecord x) = maskedCurrent x := by
  rintro ⟨f, hf⟩
  apply masked_no_coordinate_decoder 1
  exact ⟨fun t => f t 0, fun x => congrFun (hf x) 0⟩

noncomputable section

theorem masked_stage_objective :
    geometricF (stageKnowledge (rowSpace maskedMatrix) maskedStage 0) +
      geometricF (stageKnowledge (rowSpace maskedMatrix) maskedStage 1) =
    geometricF (⊥ : Submodule (ZMod 2) (maskedFirstIndex → ZMod 2)) +
      geometricF (⊤ : Submodule (ZMod 2) (maskedSecondIndex → ZMod 2)) := by
  rw [masked_first_knowledge, masked_second_knowledge]

/-- All mathematical claims of the three-bit masked-record example, final PDF
physical page 18. The example is not asserted to meet the main theorem's R ≥ 16
condition. Block indices here are zero based. -/
theorem appendix_A_example_masked :
    prefixKnowledge (rowSpace maskedMatrix) maskedStage 1 = ⊥ ∧
    stageKnowledge (rowSpace maskedMatrix) maskedStage 0 = ⊥ ∧
    stageKnowledge (rowSpace maskedMatrix) maskedStage 1 = ⊤ ∧
    ((fun i : Fin 2 => maskedMatrix 0 i.succ) = ![1, 0] ∧
      (fun i : Fin 2 => maskedMatrix 1 i.succ) = ![0, 1]) ∧
    LinearIndependent (ZMod 2) (fun j : Fin 2 => fun i : Fin 2 => maskedMatrix j i.succ) ∧
    (Fintype.card maskedFirstIndex = 1 ∧ Fintype.card maskedSecondIndex = 2) ∧
    (∀ x, maskedRecord x = maskedCurrent x + x 0 • (1 : BinaryWord 2)) ∧
    (∀ x, maskedRecord x - x 0 • (1 : BinaryWord 2) = maskedCurrent x) ∧
    (∀ i, ¬ ∃ f : BinaryWord 2 → ZMod 2, ∀ x, f (maskedRecord x) = x i) ∧
    (∀ i, ¬ ∃ b : ZMod 2, ∀ x : BinaryWord 3, b = x i) ∧
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x, f (maskedRecord x) = maskedCurrent x) ∧
    (geometricF (stageKnowledge (rowSpace maskedMatrix) maskedStage 0) +
      geometricF (stageKnowledge (rowSpace maskedMatrix) maskedStage 1) =
    geometricF (⊥ : Submodule (ZMod 2) (maskedFirstIndex → ZMod 2)) +
      geometricF (⊤ : Submodule (ZMod 2) (maskedSecondIndex → ZMod 2))) :=
  ⟨masked_prefix_first, masked_first_knowledge, masked_second_knowledge,
    masked_current_rows, masked_current_rows_independent, masked_block_cardinalities,
    maskedRecord_formula, masked_recover,
    masked_no_coordinate_decoder, masked_no_initial_coordinate,
    masked_no_current_decoder, masked_stage_objective⟩

end

end PaperMath
