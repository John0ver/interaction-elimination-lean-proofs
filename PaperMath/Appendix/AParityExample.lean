module

public import PaperMath.Appendix.AExamples
public import PaperMath.Common.CubeGeometry

@[expose] public section

namespace PaperMath

open scoped Classical

/-- The one-block, two-bit parity example, final PDF physical page 19. -/
def parityLine : Submodule (ZMod 2) (BinaryWord 2) :=
  Submodule.span (ZMod 2) {(1 : BinaryWord 2)}

def parityValue (x : BinaryWord 2) : ZMod 2 := x 0 + x 1

def parityFiber (b : ZMod 2) : Set (BinaryWord 2) := {x | parityValue x = b}

theorem parity_rowSpace : rowSpace (fun _ : Fin 1 => (1 : BinaryWord 2)) = parityLine := by
  simp [rowSpace, Matrix.row, parityLine]

theorem mem_parityLine (x : BinaryWord 2) : x ∈ parityLine ↔ x 0 = x 1 := by
  rw [parityLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hx
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp_all

theorem parityLine_orthogonal : orthogonal parityLine = parityLine := by
  ext x
  rw [mem_parityLine, mem_orthogonal_iff]
  constructor
  · intro hx
    have h := hx 1 (Submodule.mem_span_singleton_self 1)
    have hiff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    apply (hiff (x 0) (x 1)).mp
    simpa [dotProduct, Fin.sum_univ_succ] using h
  · intro hx v hv
    have hdiag := (mem_parityLine v).mp hv
    have hcalc : ∀ a b : ZMod 2, a * b + a * b = 0 := by decide
    simpa [dotProduct, Fin.sum_univ_succ, hdiag, hx] using hcalc (v 1) (x 1)

theorem parity_fibers_explicit :
    parityFiber 0 = {![0, 0], ![1, 1]} ∧ parityFiber 1 = {![0, 1], ![1, 0]} := by
  constructor <;> ext x
  all_goals
    simp only [parityFiber, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide

theorem parity_same_value_difference (x y : BinaryWord 2)
    (h : parityValue x = parityValue y) : y - x ∈ parityLine := by
  rw [mem_parityLine]
  have hcalc : ∀ x y : BinaryWord 2, parityValue x = parityValue y →
      (y - x) 0 = (y - x) 1 := by decide
  exact hcalc x y h

/-- A saturated set is exactly the union of those parity fibers whose labels occur in it. -/
theorem parity_saturated_fibers {C : Set (BinaryWord 2)} (hC : Saturated C parityLine) :
    C = ⋃ b ∈ parityValue '' C, parityFiber b := by
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.mpr ⟨parityValue x,
      Set.mem_iUnion.mpr ⟨⟨x, hx, rfl⟩, rfl⟩⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨b, hb⟩
    rcases Set.mem_iUnion.mp hb with ⟨⟨y, hy, heq⟩, hxb⟩
    have hpar : parityValue y = parityValue x := heq.trans hxb.symm
    have hmem := hC y hy (x - y) (parity_same_value_difference y x hpar)
    simpa using hmem

theorem parity_singleton_not_saturated (z : BinaryWord 2) :
    ¬ Saturated {z} parityLine := by
  intro hz
  have h := hz z (Set.mem_singleton z) 1 (Submodule.mem_span_singleton_self 1)
  have hne : ∀ z : BinaryWord 2, z + 1 ≠ z := by decide
  exact hne z h

theorem parity_admissible_singleton_impossible (z : BinaryWord 2) :
    ¬ AdmissibleCell parityLine {z} := by
  rintro ⟨_, hs⟩
  rw [parityLine_orthogonal] at hs
  exact parity_singleton_not_saturated z hs

theorem orthogonal_bot_two : orthogonal (⊥ : Submodule (ZMod 2) (BinaryWord 2)) = ⊤ := by
  ext x
  simp

theorem orthogonal_top_two : orthogonal (⊤ : Submodule (ZMod 2) (BinaryWord 2)) = ⊥ := by
  rw [← orthogonal_bot_two, orthogonal_orthogonal]

theorem complete_two_all_cells (C : Set (BinaryWord 2)) :
    Saturated C (orthogonal (⊤ : Submodule (ZMod 2) (BinaryWord 2))) := by
  rw [orthogonal_top_two]
  intro x hx v hv
  have hv0 : v = 0 := hv
  simpa [hv0] using hx

theorem unknown_two_only_cell {C : Set (BinaryWord 2)} (hC : C.Nonempty)
    (hS : Saturated C (orthogonal (⊥ : Submodule (ZMod 2) (BinaryWord 2)))) : C = Set.univ := by
  rw [orthogonal_bot_two] at hS
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z, hz⟩ := hC
  have h := hS z hz (x - z) (Submodule.mem_top)
  simpa using h

/-- The complete mathematical content of the two-bit parity-fiber example on
physical page 19. Saturation is the information constraint on candidate cells. -/
theorem appendix_A_example_parity :
    rowSpace (fun _ : Fin 1 => (1 : BinaryWord 2)) = parityLine ∧
    orthogonal parityLine = parityLine ∧
    (parityFiber 0 = {![0, 0], ![1, 1]} ∧ parityFiber 1 = {![0, 1], ![1, 0]}) ∧
    (∀ C, AdmissibleCell parityLine C → C = ⋃ b ∈ parityValue '' C, parityFiber b) ∧
    (∀ z, ¬ AdmissibleCell parityLine {z}) ∧
    (∀ C, Saturated C (orthogonal (⊤ : Submodule (ZMod 2) (BinaryWord 2)))) ∧
    (∀ C, AdmissibleCell (⊥ : Submodule (ZMod 2) (BinaryWord 2)) C → C = Set.univ) ∧
    geometricF (⊥ : Submodule (ZMod 2) (BinaryWord 2)) = 2 := by
  refine ⟨parity_rowSpace, parityLine_orthogonal, parity_fibers_explicit, ?_,
    parity_admissible_singleton_impossible, complete_two_all_cells, ?_, ?_⟩
  · intro C hC
    apply parity_saturated_fibers
    simpa only [parityLine_orthogonal] using hC.2
  · intro C hC
    exact unknown_two_only_cell hC.1 hC.2
  · simp

end PaperMath
