module

public import PaperMath.Common.FiniteAdaptiveChain
public import PaperMath.Common.FiniteKernelLaw

/-! Finite private randomization. An independent table chooses the continuation at every potential history. The table is sampled before the unknown word is observed. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical


structure Mix (α : Type*) where
  n : ℕ
  mass : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  val : Fin n → α

namespace Mix
variable {α β I : Type*}

def avg (P : Mix α) (f : α → ℝ) := ∑ i, P.mass i * f (P.val i)

def Every (P : Mix α) (f : α → Prop) : Prop := ∀ i, f (P.val i)

def pack [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (f : I → α) : Mix α where
  n := Fintype.card I
  mass i := p ((Fintype.equivFin I).symm i)
  nonneg _ := hp _
  total := ((Fintype.equivFin I).symm.sum_comp p).trans hs
  val i := f ((Fintype.equivFin I).symm i)

theorem avg_pack [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (f : I → α) (g : α → ℝ) :
    (pack p hp hs f).avg g = ∑ i, p i * g (f i) :=
  (Fintype.equivFin I).symm.sum_comp (fun i => p i * g (f i))

theorem every_pack [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (f : I → α) {g : α → Prop} (h : ∀ i, g (f i)) :
    (pack p hp hs f).Every g := fun _ => h _

def fixed (a : α) : Mix α := ⟨1,fun _ => 1,fun _ => zero_le_one,by simp,fun _ => a⟩

theorem avg_fixed (a : α) (f : α → ℝ) : (fixed a).avg f = f a := by
  change (∑ _i : Fin 1, (1:ℝ) * f a) = _
  simp

def map (P : Mix α) (g : α → β) : Mix β :=
  ⟨P.n,P.mass,P.nonneg,P.total,fun i => g (P.val i)⟩

theorem avg_map (P : Mix α) (g : α → β) (f : β → ℝ) :
    (P.map g).avg f = P.avg fun a => f (g a) := rfl

def bind (P : Mix α) (Q : α → Mix β) : Mix β :=
  pack (FiniteKernelLaw.weight P.mass (fun i => (Q (P.val i)).mass))
    (FiniteKernelLaw.weight_nonneg P.nonneg (fun _ => (Q _).nonneg))
    (FiniteKernelLaw.weight_sum P.total (fun _ => (Q _).total))
    (fun u => (Q (P.val u.1)).val u.2)

theorem avg_bind (P : Mix α) (Q : α → Mix β) (f : β → ℝ) :
    (P.bind Q).avg f = P.avg fun a => (Q a).avg f := by
  rw [bind,avg_pack,FiniteKernelLaw.expect_sigma]
  rfl

theorem every_bind (P : Mix α) (Q : α → Mix β) {f : β → Prop}
    (h : P.Every fun a => (Q a).Every f) : (P.bind Q).Every f :=
  every_pack _ _ _ _ (fun i => h i.1 i.2)

theorem avg_const (P : Mix α) (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg,← Finset.sum_mul,P.total,one_mul]

theorem avg_left (P : Mix α) (c : ℝ) (f : α → ℝ) :
    P.avg (fun a => c * f a) = c * P.avg f := by
  simp only [avg,Finset.mul_sum,mul_left_comm c]

theorem avg_sum [Fintype I] (P : Mix α) (f : I → α → ℝ) :
    P.avg (fun a => ∑ i, f i a) = ∑ i, P.avg (f i) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

variable [Fintype I]

def table (P : I → Mix α) : Mix (I → α) :=
  let B : Fin 1 → I → Type := fun _ i => Fin (P i).n
  pack (FiniteAdaptiveChain.tableWeight (β := B) (j := 0) (fun i => (P i).mass))
    (FiniteAdaptiveChain.tableWeight_nonneg (fun i => (P i).nonneg))
    (FiniteAdaptiveChain.tableWeight_sum (fun i => (P i).total))
    (fun u i => (P i).val (u i))

theorem marginal (P : I → Mix α) (i : I) (f : α → ℝ) :
    (table P).avg (fun u => f (u i)) = (P i).avg f := by
  simp only [table,avg_pack]
  exact FiniteAdaptiveChain.tableWeight_marginal (β := fun (_ : Fin 1) j => Fin (P j).n)
    (j := 0) (fun j => (P j).mass) (fun j => (P j).total) i (fun t => f ((P i).val t))

theorem table_every (P : I → Mix α) {f : I → α → Prop} (hf : ∀ i, (P i).Every (f i)) :
    (table P).Every (fun u => ∀ i, f i (u i)) := by
  simp only [table]
  apply every_pack
  exact fun w i => hf i (w i)

end Mix

end
end PaperMath.Bridge
