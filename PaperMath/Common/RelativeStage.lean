module

public import PaperMath.Common.RelativeRecord

/-! F.7. A legal row in the first block has even parity. Every later restriction extends by a single known coefficient in the first block. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked
variable {m r : ℕ}

abbrev Vector (r : ℕ) := Fin r → ZMod 2
def slice (j : Fin (m+1)) (x : World m r → ZMod 2) : Vector (r+1) := fun k => x (j,k)
def embed (j : Fin (m+1)) (v : Vector (r+1)) (t : World m r) : ZMod 2 :=
  if t.1 = j then v t.2 else 0
def extend (j : Fin (m+1)) (v : Vector (r+1)) :=
  embed j v + Pi.single (anchor m r) (∑ i, v i)

theorem sum_embed (j : Fin (m+1)) (v : Vector (r+1)) :
    ∑ t, embed j v t = ∑ i, v i := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [embed]

theorem dot_embed (j : Fin (m+1)) (v : Vector (r+1)) (x : World m r → ZMod 2) :
    dotProduct (embed j v) x = dotProduct v (slice j x) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp [embed,ite_mul,dotProduct,slice]

theorem dot_extend (j : Fin (m+1)) (v : Vector (r+1)) (x : World m r → ZMod 2) :
    dotProduct (extend j v) x = dotProduct v (slice j x) + (∑ i, v i)*x (anchor m r) := by
  rw [extend,add_dotProduct,single_dotProduct,dot_embed]

theorem known_embed (j : Fin (m+1)) {v : Vector (r+1)} (hv : ∑ i, v i = 0) :
    embed j v ∈ prefixKnowledge (rowSpace (A m r)) (time m r) (j.val+1) := by
  refine ⟨(even _ _).mpr ((sum_embed j v).trans hv),?_⟩
  rintro ⟨k,i⟩ hk
  change j.val+1 ≤ k.val at hk
  simp [embed,show k ≠ j by omega]

theorem known_extend (j : Fin (m+1)) (v : Vector (r+1)) :
    extend j v ∈ prefixKnowledge (rowSpace (A m r)) (time m r) (j.val+1) := by
  constructor
  · apply (even _ _).mpr
    simp [extend,Finset.sum_add_distrib,sum_embed,Pi.single_apply,CharTwo.add_self_eq_zero]
  · rintro ⟨k,i⟩ hk
    change j.val+1 ≤ k.val at hk
    have he : ((k,i) : World m r) ≠ anchor m r := by
      intro h
      have h' : k = 0 := congrArg Prod.fst h
      rw [h'] at hk
      exact Nat.not_succ_le_zero _ hk
    simp [extend,embed,show k ≠ j by omega,Pi.single_eq_of_ne he]

theorem restrict_embed (j : Fin (m+1)) (v : Vector (r+1)) :
    currentRestriction (time m r) j.val (embed j v) = fun k => v (coord _ j k) := by
  funext k
  have hk : k.val.1 = j := Fin.ext k.property
  change embed j v k.val = v k.val.2
  simp [embed,hk]

theorem restrict_extend (j : Fin m) (v : Vector (r+1)) :
    currentRestriction (time m r) j.succ.val (extend j.succ v) =
      fun k => v (coord _ j.succ k) := by
  rw [extend,map_add,restrict_embed]
  suffices currentRestriction (time m r) j.succ.val
      (Pi.single (anchor m r) (∑ i, v i) : World m r → ZMod 2) = 0 by rw [this,add_zero]
  funext k
  have hn : k.val ≠ anchor m r := by
    intro h
    have hk := k.property
    rw [h] at hk
    change 0 = j.val+1 at hk
    omega
  exact Pi.single_eq_of_ne hn _

theorem first (v : Block (r+1) (0 : Fin (m+1)) → ZMod 2) :
    v ∈ K (0 : Fin (m+1)) r ↔ ∑ i, v i = 0 := by
  let j := (0 : Fin (m+1))
  let w := fun i => v ((coord _ j).symm i)
  have he : ∑ i, w i = ∑ i, v i := Equiv.sum_comp (coord _ j).symm v
  constructor
  · rintro ⟨u,hu,hv⟩
    have hx : embed j w = u := by
      funext t
      rcases t with ⟨k,i⟩
      by_cases hk : k = j
      · subst k
        have h1 := congrFun hv ((coord _ j).symm i)
        rw [embed,ite_eq_left (show (j,i).1 = j from rfl)]
        exact h1.symm
      · have h0 : j.val+1 ≤ k.val := by
          change 0 < k.val
          exact Nat.pos_of_ne_zero (fun he => hk (Fin.ext he))
        simpa [embed,hk] using (hu.2 (k,i) h0).symm
    rw [← he,← sum_embed j,hx]
    exact (even _ _).mp hu.1
  · intro h
    refine ⟨_,known_embed j (he.trans h),?_⟩
    rw [restrict_embed]
    exact funext fun i => congrArg v ((coord _ j).symm_apply_apply i)

theorem later (j : Fin m) : K j.succ r = ⊤ := by
  apply top_unique
  intro v _
  let w := fun i => v ((coord _ j.succ).symm i)
  refine ⟨_,known_extend j.succ w,?_⟩
  rw [restrict_extend]
  exact funext fun i => congrArg v ((coord _ j.succ).symm_apply_apply i)

end
end PaperMath.Relative
