module

public import PaperMath.Common.BridgeProgram

/-! A finite array of independent observation programs with deterministic sample counts. The product distribution and exact total count follow by induction. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript
variable {ι α β I : Type*}

namespace Program

def map [Fintype α] (P : Program ι α) (g : α → β) : Program ι β :=
  P.chain (fun a => pure (g a))

theorem map_eval [Fintype α] (P : Program ι α) (g : α → β) (p : ι → ℝ)
    (x : ι → Bool) (f : β → ℕ → ℝ) :
    (P.map g).eval p x f = P.eval p x fun a n => f (g a) n := by
  simp only [map,chain_eval,pure_eval,zero_add]

variable [Fintype α] {n : ℕ}

def series : ∀ n : ℕ, (Fin n → Program ι α) → Program ι (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n+1, P => (P 0).chain fun a => (series n (fun i => P i.succ)).map (fun v => Fin.cons a v)

def Fixed (P : Program ι α) (p : ι → ℝ) (x : ι → Bool) (w : α → ℝ) (d : ℕ) : Prop :=
  ∀ f : α → ℕ → ℝ, P.eval p x f = ∑ a, w a * f a d

theorem series_fixed (P : Fin n → Program ι α) (p : ι → ℝ) (x : ι → Bool)
    (w : Fin n → α → ℝ) (d : ℕ) (h : ∀ i, (P i).Fixed p x (w i) d) :
    (series n P).Fixed p x (FiniteCoordinateLaw.weight w) (n*d) := by
  intro f
  induction n with
  | zero =>
    rw [series,pure_eval]
    rw [Fintype.sum_unique]
    simp only [FiniteCoordinateLaw.weight,Finset.univ_eq_empty,Finset.prod_empty,one_mul,zero_mul]
    exact congrArg (fun z : Fin 0 → α => f z 0) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [series,chain_eval,h 0]
    have ht := ih (fun i => P i.succ) (fun i => w i.succ) (fun i => h i.succ)
    simp only [map_eval]
    rw [← (FiniteProductLaw.sequenceConsEquiv (α := α) n).symm.sum_comp
      (fun u => FiniteCoordinateLaw.weight w u * f u ((n+1)*d)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ht (fun u k => f (Fin.cons a u) (k+d)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [FiniteCoordinateLaw.weight, FiniteProductLaw.sequenceConsEquiv, Equiv.coe_fn_symm_mk,
      Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.succ_mul,mul_assoc]

variable [Fintype I]

def array (P : I → Program ι α) : Program ι (I → α) :=
  (series (Fintype.card I) (fun i => P ((Fintype.equivFin I).symm i))).map
    fun v i => v (Fintype.equivFin I i)

theorem array_fixed (P : I → Program ι α) (p : ι → ℝ) (x : ι → Bool)
    (w : I → α → ℝ) (d : ℕ) (h : ∀ i, (P i).Fixed p x (w i) d) :
    (array P).Fixed p x (FiniteCoordinateLaw.weight w) (Fintype.card I * d) := by
  intro f
  let e := Fintype.equivFin I
  rw [array,map_eval,series_fixed _ p x (fun i => w (e.symm i)) d (fun i => h (e.symm i))]
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl α))
  intro v
  change (∏ i, w (e.symm i) (v i)) * f (fun i => v (e i)) _ =
    (∏ i, w i (v (e i))) * f (fun i => v (e i)) _
  congr 1
  simpa only [Equiv.apply_symm_apply] using (e.symm.prod_comp (fun i => w i (v (e i))))

end Program

end
end PaperMath.Bridge
