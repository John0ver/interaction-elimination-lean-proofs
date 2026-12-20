module

public import PaperMath.Common.GraphCore

/-! Incidence rank identity, including isolated vertices. The transpose kernel consists of the functions constant on each connected component. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

def Adj (D : Mat n r) (u v : Fin n) : Prop := ∃ e, Joins D e u v
abbrev Components (D : Mat n r) := Quot (Adj D)
def component (D : Mat n r) (u : Fin n) : Components D := Quot.mk _ u

theorem component_onto (D : Mat n r) : Function.Surjective (component D) := Quot.mk_surjective

noncomputable instance compFinite (D : Mat n r) : Fintype (Components D) :=
  Fintype.ofSurjective (component D) (component_onto D)

def pull (D : Mat n r) : (Components D → ZMod 2) →ₗ[ZMod 2] Bits n where
  toFun f := fun u => f (component D u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_inj (D : Mat n r) : Function.Injective (pull D) := by
  intro f g h
  funext c
  obtain ⟨u,rfl⟩ := component_onto D c
  exact congrFun h u

theorem col_value (x : Bits n) {e : Fin r} {u v : Fin n} (h : Joins D e u v) :
    D.transpose.mulVec x e = x u + x v := by
  rw [Matrix.mulVec_transpose]
  change dotProduct x (D.col e) = _
  rw [h.2,dotProduct_add,point,point,dotProduct_single_one,dotProduct_single_one]

theorem transpose_kernel (hD : Incidence D) :
    LinearMap.ker D.transpose.mulVecLin = LinearMap.range (pull D) := by
  ext x
  constructor
  · intro hx
    have h (u v : Fin n) (ha : Adj D u v) : x u = x v := by
      obtain ⟨e,he⟩ := ha
      have h0 : D.transpose.mulVec x = 0 := hx
      have hv : x u + x v = 0 := (col_value x he).symm.trans (congrFun h0 e)
      exact add_right_cancel (hv.trans (CharTwo.add_self_eq_zero (x v)).symm)
    exact ⟨Quot.lift x h,rfl⟩
  · rintro ⟨f,rfl⟩
    change D.transpose.mulVec (pull D f) = 0
    funext e
    obtain ⟨u,v,he⟩ := hD e
    have hh : component D u = component D v := Quot.sound (show Adj D u v from ⟨e,he⟩)
    rw [col_value _ he]
    change f (component D u) + f (component D v) = 0
    rw [hh,CharTwo.add_self_eq_zero]

theorem rank_components (hD : Incidence D) : D.rank + Fintype.card (Components D) = n := by
  have h := D.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [transpose_kernel hD,LinearMap.finrank_range_of_inj (pull_inj D),
    Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at h
  rw [← D.rank_transpose]
  exact h

local instance compEq (D : Mat n r) : DecidableEq (Components D) := Classical.decEq _

def vertices (D : Mat n r) (c : Components D) := Finset.univ.filter fun u => component D u = c

theorem component_degree (hD : Incidence D) (hb : Bounded D) (c : Components D) :
    (∑ u ∈ vertices D c, (inc D Finset.univ u).card) + 16 ≤ 16*(vertices D c).card := by
  have h0 : 0 < (vertices D c).card := by
    obtain ⟨u,hu⟩ := component_onto D c
    exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  by_cases h : 1 < (vertices D c).card
  · have h1 := Finset.sum_le_sum (s := vertices D c) fun u _ => hb u
    rw [Finset.sum_const,smul_eq_mul] at h1
    omega
  · have hz (u) (hu : u ∈ vertices D c) : (inc D Finset.univ u).card = 0 := by
      by_contra! hp
      obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
      obtain ⟨v,hj⟩ := hD.other e (Finset.mem_filter.mp he).2
      have hc : component D u = component D v := Quot.sound (show Adj D u v from ⟨e,hj⟩)
      have hv : v ∈ vertices D c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hc.symm.trans (Finset.mem_filter.mp hu).2⟩
      exact h (Finset.one_lt_card.mpr ⟨u,hu,v,hv,hj.1⟩)
    rw [Finset.sum_eq_zero hz]
    omega

theorem rank_bounds (hD : Incidence D) (hb : Bounded D) (hd : dense n r) :
    r ≤ 8*D.rank ∧ 5*D.rank ≤ 2*r := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => component_degree hD hb c)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Finset.mul_sum] at h
  unfold vertices at h
  rw [Finset.sum_fiberwise Finset.univ (component D) (fun u => (inc D Finset.univ u).card),
    degree_sum hD, Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
      (component D)] at h
  simp only [Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] at h
  have hm := rank_components hD
  unfold dense at hd
  omega

end
end PaperMath.Graph
