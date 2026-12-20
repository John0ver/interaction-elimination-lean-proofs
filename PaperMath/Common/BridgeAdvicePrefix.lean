module

public import PaperMath.Common.BridgeAdviceLesson

/-! The first paid message law is the pushforward of the very experiment used to prove reliability. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol BoundedBlock MExamples MeasureTheory InformationTheory


namespace Advice
variable {ι : Type*} [Fintype ι] {m : ℕ}

open scoped ENNReal
local instance : MeasurableSpace Bool := ⊤

def row (i j : ι) : Matrix Unit ι (ZMod 2) :=
  Matrix.of fun _ => Pi.single i 1 + Pi.single j 1

theorem value (i j : ι) (x : ι → ZMod 2) :
    (row i j).mulVec x () = x i + x j := by
  change dotProduct (Pi.single i 1 + Pi.single j 1) x = _
  simp [add_dotProduct]

def extend (i j : ι) (x : TwoBits) (z : ι → ZMod 2) : ι → ZMod 2 :=
  Function.update (Function.update z i (bitValue x.1)) j (bitValue x.2)

theorem record {i j : ι} (h : i ≠ j) (x : TwoBits) (z : ι → ZMod 2) :
    (row i j).mulVec (extend i j x z) () = bitValue (firstMessage x) := by
  rw [value,← linear_parity_record]
  simp [dotProduct, Fin.sum_univ_two, extend,h,bitWord]

variable (W : Workflow ι Unit m)

def law (b : Bool) (x : ι → ZMod 2) : Measure Bool :=
  ((policy W).X b).μ.map fun z => ((policy W).X b).P.expertBit (W.M.mulVec x) z.1.2 []

theorem at_start (b : Bool) (x : ι → ZMod 2) (a : (policy W).Seed) :
    let Q := ((policy W).X b).P
    Q.parser [] = .expert ∧ Q.agent a [] [] = .takeExpertBit ∧
    Q.expertAbandons (W.M.mulVec x) () [] = false ∧
    Q.expertBit (W.M.mulVec x) () [] = message (W.M.mulVec x ()) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem message_law {i j : ι} (h : i ≠ j) (hr : W.M = row i j)
    (b : Bool) (x : TwoBits) (z : ι → ZMod 2) :
    law W b (extend i j x z) = messageLaw x := by
  change Measure.map (fun _ => message (W.M.mulVec (extend i j x z) ()))
    ((policy W).X b).μ = _
  rw [hr,record h,message_value,Measure.map_const]
  simp [messageLaw]

/-- The very first bit, taken before any private read, separates the two
worlds with arbitrary additional coordinates and either private bit. -/
theorem appendix_M2 {i j : ι} (h : i ≠ j) (hr : W.M = row i j)
    (hd : W.δ ≤ 1/8) (b : Bool) (z : ι → ZMod 2) :
    ((policy W).X b).Reliable W.δ ∧ (policy W).fees ∈ (classes W).linear ∧
    (∀ x a, ∃ H, endpoint ((policy W).C b) x a H ∧
      paidWord H = [message (W.M.mulVec x ())]) ∧
    klDiv (law W b (extend i j (false,false) z)) (law W b (extend i j (false,true) z)) = ∞ := by
  have hf := feasible W hd
  refine ⟨((policy W).model hf.1).reliable b,hf.2.1,(policy W).last_word b,?_⟩
  rw [message_law W h hr,message_law W h hr]
  exact remark_M2_message_divergence

end Advice

end
end PaperMath.Bridge
