module

public import PaperMath.Common.DesignBinary
public import PaperMath.Common.BridgeModel

/-! O.1. Minimax lower bound for stopped binary tests on the original transcript probability space, without any dimension or integrability assumption. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Bridge Transcript Transcript.Protocol BSC Observation MeasureTheory


open scoped ENNReal

/-- One hidden bit, fixed public crossover p, and an expert with a
constant record. Randomized stopping rules and infinite means are allowed. -/
structure Test (p δ : ℝ) where
  A : Type
  E : Type
  [spaceA : MeasurableSpace A]
  [spaceE : MeasurableSpace E]
  X : Bool → Experiment Unit Unit A E 1
  zero : ∀ b, (X b).M = 0
  rate : ∀ b, (X b).p () = p
  bit : ∀ b, (X b).u = b
  parser : ∀ b, (X b).P.parser = (X false).P.parser
  allowed : ∀ b, (X b).P.allowed = (X false).P.allowed
  expert : ∀ b, (X b).P.expertBit = (X false).P.expertBit
  abandon : ∀ b, (X b).P.expertAbandons = (X false).P.expertAbandons
  privateA : ∀ b, (X b).privateA = (X false).privateA
  privateE : ∀ b, (X b).privateE = (X false).privateE
  reliable : ∀ b, (X b).Reliable δ
  C : ∀ b, (X b).Ledger
  ends : ∀ b x, ∀ᵐ z ∂(X b).μ, ∃ H, endpoint (C b) x z H

attribute [instance] Test.spaceA Test.spaceE

variable {p δ : ℝ}

def calls (D : Test p δ) (b : Bool) (x : Unit → ZMod 2) :=
  ∫⁻ z, ((D.C b).queries x z () : ℝ≥0∞) ∂(D.X b).μ

def maximum (D : Test p δ) := ⨆ b, ⨆ x, calls D b x
def optimum (p δ : ℝ) := ⨅ D : Test p δ, maximum D

theorem pointwise (hd : 0 < δ) (he : δ ≤ 1/8)
    (D : Test p δ) (b : Bool) (x : Unit → ZMod 2) :
    ENNReal.ofReal (7 * Real.log (1/δ) / (16 * Real.log 7)) ≤ calls D b x := by
  have h : ReadsOnly (D.X b).M ∅ := by
    intro v w _
    simp [D.zero b]
  exact binary_charge hd he (D.C b) (D.reliable b) h x (by simp : () ∉ (∅ : Finset Unit))

theorem lower (hd : 0 < δ) (he : δ ≤ 1/8) (p : ℝ) :
    ENNReal.ofReal (7 * Real.log (1/δ) / (16 * Real.log 7)) ≤ optimum p δ := by
  refine le_iInf fun D => (pointwise hd he D false 0).trans ?_
  exact le_iSup_of_le false (le_iSup_of_le 0 le_rfl)

end
end PaperMath.Design.OneBit
