module

public import PaperMath.Common.BridgeEvidenceHistory
public import PaperMath.Common.EvidenceBasis

/-! For a public invertible blockwise transformation the zero-extended answer changes by the same map, and fixed label matrices admit the inverse change. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι ρ : Type*} {m : ℕ}

namespace Coordinates

open Evidence
variable {d : ι → Fin m} (T : Basis d)

def answerEquiv : BlockAnswer ι ≃ BlockAnswer ι :=
  Equiv.prodCongr (basisMap T).toEquiv (Equiv.refl Bool)

theorem block (b : Bool) (x : Evidence.Word ι) (j : ℕ) :
    answerEquiv T (blockAnswer d b x j) = blockAnswer d b (basisMap T x) j := by
  refine Prod.ext ?_ rfl
  change basisMap T (blockAnswer d b x j).1 = _
  apply Evidence.ext (d := d)
  intro l
  have h (z : Evidence.Word ι) :
      part d l (blockAnswer d b z j).1 = if l.val = j then part d l z else 0 := by
    funext i
    by_cases h : l.val = j <;> simp [part,blockAnswer,i.property,h]
  change part d l (pack T (blockAnswer d b x j).1) = _
  rw [Evidence.read,h,h]
  change _ = if l.val = j then part d l (pack T x) else 0
  rw [Evidence.read]
  split <;> simp

theorem truth (b : Bool) (x : Evidence.Word ι) :
    blockAnswer d b (basisMap T x) = answerEquiv T ∘ blockAnswer d b x :=
  funext fun j => (block T b x j).symm

theorem inverse_truth (b : Bool) (z : Evidence.Word ι) :
    blockAnswer d b ((basisMap T).symm z) = (answerEquiv T).symm ∘ blockAnswer d b z := by
  funext j
  apply (answerEquiv T).injective
  rw [block,LinearEquiv.apply_symm_apply,Function.comp_apply,Equiv.apply_symm_apply]

theorem local_data (x y : Evidence.Word ι) (i : ι)
    (h : ∀ k, d k = d i → x k = y k) :
    observedBits (basisMap T x) i = observedBits (basisMap T y) i := by
  apply (observedBits_eq_iff _ _ i).mpr
  have e : part d (d i) x = part d (d i) y := funext fun k => h _ k.property
  exact congrFun (congrArg (T (d i)) e) ⟨i,rfl⟩

variable [Fintype ι]
def inverseMatrix (S : Matrix ρ ι (ZMod 2)) := reform (d := d) (fun j => (T j).symm) S

theorem inverse_record (S : Matrix ρ ι (ZMod 2)) (x : Evidence.Word ι) :
    (inverseMatrix T S).mulVec x = S.mulVec (basisMap T x) := by
  rw [inverseMatrix,record]
  rfl

theorem reform_inverse (S : Matrix ρ ι (ZMod 2)) : reform T (inverseMatrix T S) = S := by
  have h (x : Evidence.Word ι) : (reform T (inverseMatrix T S)).mulVec x = S.mulVec x := by
    rw [record,inverse_record,LinearEquiv.apply_symm_apply]
  ext a i
  have he := h (Pi.single i 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  exact congrFun he a

theorem inverse_legal {κ : Type*} (A : Matrix ρ ι (ZMod 2)) (S : Matrix κ ι (ZMod 2))
    (h : rowSpace S ≤ rowSpace (reform T A)) :
    rowSpace (inverseMatrix T S) ≤ rowSpace A := by
  apply (legal T A _).mp
  rwa [reform_inverse]

end Coordinates

end
end PaperMath.Bridge
