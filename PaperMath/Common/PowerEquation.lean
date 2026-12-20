module

public import PaperMath.Appendix.J3

/-! J.19 and J.21 in the original order of coefficients, including the empty support. -/
@[expose] public section
namespace PaperMath.PowerLocator
noncomputable section
open scoped Classical
open Polynomial
variable {ι K : Type*} [Field K]

/-- Here the free coefficients are read in the order λ₁,...,λᵥ of J.19. -/
def KeyEquation (S : ℕ → K) (v : ℕ) (Λ : K[X]) (k : ℕ) :=
  S k + ∑ i ∈ Finset.range v, Λ.coeff (i+1) * S (k-(i+1))

theorem keyEquation_eq (S : ℕ → K) (P : K[X]) (hm : P.Monic) (j : ℕ) :
    KeyEquation S P.natDegree P.reverse (j + P.natDegree) =
    ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * S (j+i) := by
  rw [← Finset.sum_range_reflect (fun i => P.coeff i * S (j+i)) (P.natDegree+1)]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ',Nat.sub_zero,hm.coeff_natDegree,one_mul]
  conv_rhs => rw [add_comm]
  unfold KeyEquation
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h : i+1 ≤ P.natDegree := Finset.mem_range.mp hi
  rw [coeff_reverse,revAt_le h,Nat.add_sub_assoc h]

theorem appendix_J19 (S : ℕ → K) (P : K[X]) (t : ℕ) :
    Consistent S t P ↔ P.Monic ∧ P.natDegree ≤ t ∧
      ∀ k, P.natDegree < k → k ≤ 2*t → KeyEquation S P.natDegree P.reverse k = 0 := by
  constructor
  · rintro ⟨hm,hd,h⟩
    refine ⟨hm,hd,fun k h₁ h₂ => ?_⟩
    have e : k-P.natDegree+P.natDegree = k := by omega
    have he := keyEquation_eq S P hm (k-P.natDegree)
    rw [e] at he
    exact he.trans (h _ (by omega) (by omega))
  · rintro ⟨hm,hd,h⟩
    refine ⟨hm,hd,fun j hj he => ?_⟩
    rw [← keyEquation_eq S P hm j]
    exact h _ (by omega) he

theorem degree_zero (S : ℕ → K) (t : ℕ) :
    Consistent S t 1 ↔ ∀ k, 1 ≤ k → k ≤ 2*t → S k = 0 := by
  simp [appendix_J19,KeyEquation,monic_one,Nat.succ_le_iff]

theorem locator_degree (s : Finset ι) (a : ι → K) (hne : ∀ i, a i ≠ 0) :
    (Lagrange.nodal s a).reverse.natDegree = s.card ∧
    (Lagrange.nodal s a).reverse.coeff 0 = 1 := by
  have h0 : (Lagrange.nodal s a).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact Lagrange.eval_nodal_not_at_node (fun i _ h => hne i h.symm)
  refine ⟨le_antisymm ((reverse_natDegree_le _).trans_eq Lagrange.natDegree_nodal) ?_,
    (coeff_zero_reverse _).trans Lagrange.nodal_monic⟩
  apply le_natDegree_of_ne_zero
  rwa [coeff_reverse,Lagrange.natDegree_nodal,revAt_le le_rfl,Nat.sub_self]

theorem appendix_J21 [CharP K 2] {S : ℕ → K} {s : Finset ι} {a : ι → K} {t : ℕ}
    (hS : Represents S t a s) (hs : s.card ≤ t) (hne : ∀ i, a i ≠ 0) :
    let Λ := ∏ i ∈ s, (1 + C (a i) * X)
    Λ.natDegree = s.card ∧ Λ.coeff 0 = 1 ∧
      ∀ k, s.card < k → k ≤ 2*t → KeyEquation S s.card Λ k = 0 := by
  obtain ⟨hd,hc⟩ := locator_degree s a hne
  have h := ((appendix_J19 _ _ _).mp (hS.consistent_nodal hs)).2.2
  rw [Lagrange.natDegree_nodal] at h
  simp only [← locator_product s a]
  exact ⟨hd,hc,h⟩

end
end PaperMath.PowerLocator
