module

public import PaperMath.Appendix.M1

/-! B.20–B.21. Retention of likely pairs in a finite set of signatures.
Discarded mass is placed on a distinguished signature with the event bit
off. Its value never enters the retained posterior. -/
@[expose] public section
namespace PaperMath.Interactive
noncomputable section
open RetainedAccounting FiniteConditioning
open scoped Classical
variable {ι σ : Type*} [Fintype ι] [Fintype σ]

structure Pairs (ι σ : Type*) [Fintype ι] [Fintype σ] where
  mass : (ι → ZMod 2) → σ → ℝ
  nonneg : ∀ x s, 0 ≤ mass x s
  subprob : ∀ x, ∑ s, mass x s ≤ 1
  dummy : σ

namespace Pairs
variable (P : Pairs ι σ) (η : ℝ)

def keep (x : ι → ZMod 2) (s : σ) : ℝ :=
  if η ≤ P.mass x s then P.mass x s else 0

def total (x : ι → ZMod 2) : ℝ := ∑ s, P.keep η x s

def joint : EventLaw ι σ := fun u b =>
  (if b then P.keep η u.1 u.2 else if u.2 = P.dummy then 1 - P.total η u.1 else 0) /
    (Fintype.card (ι → ZMod 2) : ℝ)

theorem keep_bounds (x : ι → ZMod 2) (s : σ) :
    0 ≤ P.keep η x s ∧ P.keep η x s ≤ P.mass x s := by
  unfold keep
  split_ifs <;> simp [P.nonneg]

theorem total_le_one (x : ι → ZMod 2) : P.total η x ≤ 1 :=
  (Finset.sum_le_sum (fun s _ => (P.keep_bounds η x s).2)).trans (P.subprob x)

theorem keep_lower (hη : 0 ≤ η) (x : ι → ZMod 2) (s : σ) :
    P.mass x s - η ≤ P.keep η x s := by
  unfold keep
  split_ifs <;> linarith

theorem total_lower (hη : 0 ≤ η) (x : ι → ZMod 2) :
    (∑ s, P.mass x s) - Fintype.card σ * η ≤ P.total η x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ => P.keep_lower η hη x s)
  rwa [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h

theorem joint_nonneg (u : (ι → ZMod 2) × σ) (b : Bool) : 0 ≤ P.joint η u b := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  split_ifs
  · exact (P.keep_bounds η u.1 u.2).1
  · exact sub_nonneg.mpr (P.total_le_one η _)
  · exact le_rfl

theorem joint_uniform (x : ι → ZMod 2) :
    (∑ s, ∑ b, P.joint η (x,s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ) := by
  simp only [Fintype.sum_bool,joint, Bool.false_eq_true,ite_true,ite_false,
    Finset.sum_add_distrib,← Finset.sum_div]
  simp [total,add_sub_cancel]

theorem joint_mass :
    eventMass (P.joint η) = (∑ x, P.total η x) / (Fintype.card (ι → ZMod 2) : ℝ) := by
  rw [eventMass,Fintype.sum_prod_type]
  simp only [joint,ite_true,total,← Finset.sum_div]

theorem event_lower {g : ℝ} (h : ∀ x, g ≤ P.total η x) : g ≤ eventMass (P.joint η) := by
  rw [P.joint_mass]
  have hn : 0 < (Fintype.card (ι → ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hn]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)

theorem threshold_on_support (u : (ι → ZMod 2) × σ)
    (hu : 0 < retainedLaw (P.joint η) u) : η ≤ P.mass u.1 u.2 := by
  by_contra h
  simp [retainedLaw,joint,keep,h] at hu

theorem marginal_size {M : ℕ} (hm : Fintype.card σ ≤ M) :
    (Finset.univ.filter (fun s => 0 < marginal (retainedLaw (P.joint η)) Prod.snd s)).card ≤ M :=
  (Finset.card_filter_le _ _).trans (by simpa using hm)

end Pairs
end
end PaperMath.Interactive
