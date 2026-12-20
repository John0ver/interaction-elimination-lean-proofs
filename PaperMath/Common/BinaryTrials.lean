module

public import PaperMath.Common.BridgeModel
public import PaperMath.Common.BridgeWord
public import PaperMath.Common.DesignBinary

/-! O.1. A single noisy distinction with an arbitrary decision function on n responses. The original stopping history has exactly n observations and the product law. -/
@[expose] public section
namespace PaperMath.Design.OneBit
noncomputable section
open scoped Classical
open Bridge Transcript Transcript.Protocol BSC Observation MeasureTheory


/-- Repeated observations of the only coordinate, followed by any
decision rule on the resulting finite word. -/
def samples {β : Type*} : (n : ℕ) → ((Fin n → Bool) → β) → Script Unit β
  | 0, f => .last (f Fin.elim0)
  | n+1, f => .ask () fun b => samples n (fun w => f (Fin.cons b w))

theorem valid {β : Type*} (n : ℕ) (f : (Fin n → Bool) → β) :
    (samples n f).Valid (fun _ => 0) 0 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨rfl,fun _ => ih _⟩

theorem length {β : Type*} (n : ℕ) (f : (Fin n → Bool) → β)
    (truth : ℕ → β) (world : Unit → Bool) (r : Reads Unit) (w : Noise Unit) :
    ((samples n f).run truth world 0 r w).1.length = r.length + n := by
  induction n generalizing r w with
  | zero => rfl
  | succ n ih =>
    change ((samples n (fun v => f (Fin.cons (Bool.xor (world ()) (w 0 ())) v))).run
      truth world 0 (r ++ [((),Bool.xor (world ()) (w 0 ()))]) (fun j => w (j+1))).1.length = _
    rw [ih,List.length_append]
    simp only [List.length_singleton]
    omega

theorem probability (p : ℝ) (b : Bool) (n : ℕ) (v : Fin n → Bool) :
    bitObservationLaw p b n v = ∏ j, responseMass p b (v j) := by
  unfold bitObservationLaw FiniteProductLaw.weight
  apply Finset.prod_congr rfl
  intro j _
  change matchingWeight p (Bool.xor b (v j)) = _
  cases b <;> cases v j <;> simp [matchingWeight,responseMass]

theorem samples_law {β : Type*} (p : ℝ) (x : Unit → Bool) (truth : ℕ → β)
    (n : ℕ) (f : (Fin n → Bool) → β) (g : Bool → ℕ → ℝ) :
    (samples n f).avg (fun _ => p) x truth 0 g =
      ∑ w, bitObservationLaw p (x ()) n w * g (decide (f w = truth 0)) n := by
  simp_rw [probability]
  induction n generalizing g with
  | zero =>
    rw [samples,Script.avg,Fintype.sum_unique]
    simp
    exact congrArg (fun v : Fin 0 → Bool => g (decide (f v = truth 0)) 0) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [samples,Script.avg]
    simp_rw [ih,Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    rintro ⟨b,v⟩
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
    rfl

end
end PaperMath.Design.OneBit
