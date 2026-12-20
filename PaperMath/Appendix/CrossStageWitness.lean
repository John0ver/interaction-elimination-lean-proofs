module

public import PaperMath.Appendix.AExamples
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The three-coordinate examples on PDF pages 29–30 and 43,94.
The alternatives in B.3 can use a different future. In F.2/N.2 equal stage
spaces do not imply any initial deterministic decoder in either direction. -/
@[expose] public section
namespace PaperMath.CrossStageWitness
open scoped Classical

def directMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 1]

theorem direct_formula : ∀ x : BinaryWord 3, directMatrix.mulVec x = maskedCurrent x := by
  decide

theorem direct_first : stageKnowledge (rowSpace directMatrix) maskedStage 0 = ⊥ := by
  have zeroFirst : ∀ v ∈ rowSpace directMatrix, v 0 = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      fin_cases i <;> rfl
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  apply le_antisymm _ bot_le
  rintro _ ⟨v, hv, rfl⟩
  have h0 := zeroFirst v hv.1
  have h1 : v 1 = 0 := hv.2 1 (by decide)
  have h2 : v 2 = 0 := hv.2 2 (by decide)
  have heq : v = 0 := by funext i; fin_cases i <;> assumption
  rw [heq, map_zero]
  exact Submodule.zero_mem _

theorem direct_second : stageKnowledge (rowSpace directMatrix) maskedStage 1 = ⊤ := by
  apply le_antisymm le_top
  intro v _
  let a := v ⟨1, rfl⟩
  let b := v ⟨2, rfl⟩
  let w := a • directMatrix.row 0 + b • directMatrix.row 1
  have hw : w ∈ rowSpace directMatrix :=
    Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨w, ?_, ?_⟩
  · change w ∈ prefixKnowledge (rowSpace directMatrix) maskedStage 2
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

/-- Which first answers have a same-record completion? -/
def compatibleFirst (record : BinaryWord 2) : Set (ZMod 2) :=
  {a | ∃ y : BinaryWord 3, y 0 = a ∧ maskedRecord y = record}

theorem both_first_answers (record : BinaryWord 2) : compatibleFirst record = Set.univ := by
  ext a
  change (∃ y : BinaryWord 3, y 0 = a ∧ maskedRecord y = record) ↔ True
  refine iff_true_intro ⟨![a,record 0 - a,record 1 - a], rfl, ?_⟩
  rw [maskedRecord_formula]
  funext i
  fin_cases i <;> simp [maskedCurrent]

theorem fixed_future_unique : ∀ x y : BinaryWord 3,
    maskedRecord x = maskedRecord y → maskedCurrent x = maskedCurrent y → x = y := by
  decide

/-- The fixed suffix misses the witness for the first bit 1. -/
theorem appendix_B_future_witness :
    stageKnowledge (rowSpace maskedMatrix) maskedStage 0 = ⊥ ∧
    compatibleFirst (maskedRecord ![0,0,0]) = Set.univ ∧
    maskedRecord ![1,1,1] = maskedRecord ![0,0,0] ∧
    (∀ y : BinaryWord 3, y 0 = 1 → maskedRecord y = maskedRecord ![0,0,0] →
      y = ![1,1,1]) ∧
    (¬ ∃ y : BinaryWord 3, y 0 = 1 ∧ maskedCurrent y = ![0,0] ∧
      maskedRecord y = maskedRecord ![0,0,0]) := by
  exact ⟨masked_first_knowledge, both_first_answers _, by decide, by decide, by decide⟩

/-- Both records become interchangeable when the calibration bit is known. -/
theorem appendix_N_incomparable_records :
    (∀ j : Fin 2, stageKnowledge (rowSpace maskedMatrix) maskedStage j.val =
      stageKnowledge (rowSpace directMatrix) maskedStage j.val) ∧
    (maskedRecord ![0,0,0] = maskedRecord ![1,1,1] ∧
      directMatrix.mulVec ![0,0,0] ≠ directMatrix.mulVec ![1,1,1]) ∧
    (directMatrix.mulVec ![0,0,0] = directMatrix.mulVec ![1,0,0] ∧
      maskedRecord ![0,0,0] ≠ maskedRecord ![1,0,0]) ∧
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x, f (maskedRecord x) = directMatrix.mulVec x) ∧
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x, f (directMatrix.mulVec x) = maskedRecord x) ∧
    (∀ x, maskedRecord x - x 0 • (1 : BinaryWord 2) = directMatrix.mulVec x) ∧
    (∀ x, directMatrix.mulVec x + x 0 • (1 : BinaryWord 2) = maskedRecord x) := by
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact masked_first_knowledge.trans direct_first.symm
    · exact masked_second_knowledge.trans direct_second.symm
  · rintro ⟨f, hf⟩
    exact masked_no_current_decoder ⟨f, fun x => (hf x).trans (direct_formula x)⟩
  · rintro ⟨f, hf⟩
    have h : directMatrix.mulVec ![0,0,0] = directMatrix.mulVec ![1,0,0] := by decide
    have hne : maskedRecord ![0,0,0] ≠ maskedRecord ![1,0,0] := by decide
    exact hne (by rw [← hf, ← hf, h])
  · intro x
    rw [direct_formula, masked_recover]
  · intro x
    rw [direct_formula, maskedRecord_formula]

variable {κ : Type*} [Fintype κ]

def pad (A : Matrix (Fin 2) (Fin 3) (ZMod 2)) (κ : Type*) :
    Matrix (Fin 2) (Fin 3 ⊕ κ) (ZMod 2) :=
  Matrix.fromCols A 0

theorem pad_record (A : Matrix (Fin 2) (Fin 3) (ZMod 2)) (x : BinaryWord 3)
    (tail : κ → ZMod 2) :
    (pad A κ).mulVec (Sum.elim x tail) = A.mulVec x := by
  simp [pad]

/-- Adding arbitrary later truth coordinates with zero expert columns leaves
both indistinguishability witnesses valid, even with the tail held fixed. -/
theorem padded_witnesses (tail : κ → ZMod 2) :
    let world := fun x : BinaryWord 3 => Sum.elim x tail
    let t := fun x => (pad maskedMatrix κ).mulVec (world x)
    let z := fun x => (pad directMatrix κ).mulVec (world x)
    t ![0,0,0] = t ![1,1,1] ∧ z ![0,0,0] ≠ z ![1,1,1] ∧
    z ![0,0,0] = z ![1,0,0] ∧ t ![0,0,0] ≠ t ![1,0,0] := by
  simp only [pad_record]
  decide

theorem large_instance (k : ℕ) (hk : 13 ≤ k) :
    16 ≤ Fintype.card (Fin 3 ⊕ Fin k) ∧
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x,
      f ((pad maskedMatrix (Fin k)).mulVec x) = (pad directMatrix (Fin k)).mulVec x) ∧
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x,
      f ((pad directMatrix (Fin k)).mulVec x) = (pad maskedMatrix (Fin k)).mulVec x) := by
  refine ⟨by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    apply appendix_N_incomparable_records.2.2.2.1
    refine ⟨f, fun x => ?_⟩
    simpa only [pad_record, maskedRecord] using hf (Sum.elim x (0 : Fin k → ZMod 2))
  · rintro ⟨f, hf⟩
    apply appendix_N_incomparable_records.2.2.2.2.1
    refine ⟨f, fun x => ?_⟩
    simpa only [pad_record, maskedRecord] using hf (Sum.elim x (0 : Fin k → ZMod 2))

end PaperMath.CrossStageWitness
