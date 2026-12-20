module

public import PaperMath.Common.GeometricStageExecution
public import PaperMath.Common.OffsetCertificate
public import PaperMath.Common.OneBlock

/-! Worked example D.1. Embed the masked three-coordinate block between a single bit and any additional block of at least twelve coordinates. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open GeometricStageExecution OffsetExample 


namespace Delayed

abbrev Index (n : ℕ) := Unit ⊕ Fin 3 ⊕ Fin n

variable {n : ℕ}

def start : Index n := Sum.inl ()
def slot (i : Fin 3) : Index n := Sum.inr (Sum.inl i)

def stage : Index n → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def matrix (n : ℕ) : Matrix (Fin 2) (Index n) (ZMod 2) :=
  Matrix.of fun i => Pi.single (slot i.castSucc) 1 + Pi.single start 1

def world (a : ZMod 2) (z : BinaryWord 3) (y : BinaryWord n) : Index n → ZMod 2
  | .inl _ => a
  | .inr (.inl i) => z i
  | .inr (.inr k) => y k

theorem matrix_eq (x : Index n → ZMod 2) :
    (matrix n).mulVec x = record (x start) (x ∘ slot) := by
  funext i
  change dotProduct (Pi.single (slot i.castSucc) 1 + Pi.single start 1) x = _
  simp only [add_dotProduct]
  fin_cases i <;> simp [record]

theorem actual_record (a : ZMod 2) (z : BinaryWord 3) (y : BinaryWord n) :
    (matrix n).mulVec (world a z y) = record a z := by
  rw [matrix_eq]; rfl

theorem width_pos (hn : 12 ≤ n) (j : Fin 3) : 1 ≤ stageWidth (stage (n := n)) j := by
  apply Fintype.card_pos_iff.mpr
  fin_cases j
  · exact ⟨start,rfl⟩
  · exact ⟨slot 0,rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0,by omega⟩),rfl⟩

def middle (n : ℕ) : Fin 3 ≃ Block (stage (n := n)) 1 :=
  Equiv.ofBijective (fun i => ⟨slot i,rfl⟩) (by
    constructor
    · intro i j h
      have he : (slot i : Index n) = slot j := congrArg Subtype.val h
      simpa [slot] using he
    · rintro ⟨_ | (i | k),h⟩
      · simp [stage] at h
      · exact ⟨i,rfl⟩
      · simp [stage] at h)

theorem middle_size : stageWidth (stage (n := n)) 1 = 3 := by
  exact (Fintype.card_congr (middle n)).symm.trans (Fintype.card_fin 3)

theorem large (hn : 12 ≤ n) : 16 ≤ Fintype.card (Index n) := by
  simp [Index]
  omega

end Delayed

end
end PaperMath.Bridge
