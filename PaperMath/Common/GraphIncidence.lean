module

public import PaperMath.Common.CompletePower
public import PaperMath.Common.CompleteKernel

/-! L.1. An edge-labelled graph on n vertices, represented by its actual
binary incidence matrix. Each column specifies two distinct endpoints.
Simple graphs have distinct columns. A circuit is a minimal nonempty
even edge set. Closed traversal, disjoint cycle decomposition and the
interpretation of bridges are proved below in this development. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

abbrev Bits (r : ℕ) := Fin r → ZMod 2
abbrev Mat (n r : ℕ) := Matrix (Fin n) (Fin r) (ZMod 2)
abbrev Edges (r : ℕ) := Finset (Fin r)
abbrev supp (x : Bits r) := binarySupport x
abbrev ind (F : Edges r) := PowerLocator.supportWord F
def point (u : Fin n) : Bits n := Pi.single u 1
def wt (x : Bits r) := (supp x).card

def Joins (D : Mat n r) (e : Fin r) (u v : Fin n) : Prop :=
  u ≠ v ∧ D.col e = point u + point v
def Incidence (D : Mat n r) : Prop := ∀ e, ∃ u v, Joins D e u v
def Simple (D : Mat n r) : Prop := Incidence D ∧ Function.Injective D.col
def inc (D : Mat n r) (F : Edges r) (u : Fin n) := F.filter (fun e => D u e ≠ 0)
def Bounded (D : Mat n r) : Prop := ∀ u, (inc D Finset.univ u).card ≤ 8
def NoBridge (D : Mat n r) : Prop := ∀ e, ∃ x, D.mulVec x = 0 ∧ x e ≠ 0
def EvenSet (D : Mat n r) (F : Edges r) : Prop := D.mulVec (ind F) = 0
def Circuit (D : Mat n r) (F : Edges r) : Prop :=
  F.Nonempty ∧ EvenSet D F ∧ ∀ S ⊆ F, S.Nonempty → EvenSet D S → S = F
def Girth (D : Mat n r) (g : ℕ) : Prop :=
  (∀ F, Circuit D F → g ≤ F.card) ∧ ∃ F, Circuit D F ∧ F.card = g
def dense (n r : ℕ) := 5*n ≤ 2*r
def d₀ (n : ℕ) := 2 * Nat.clog 2 n + 2
def mass (D : Mat n r) := tau 0 (LinearMap.ker D.mulVecLin : Set (Bits r))
def Promise (D : Mat n r) (g : ℕ) : Prop :=
  Simple D ∧ Bounded D ∧ NoBridge D ∧ dense n r ∧ Girth D g

@[simp] theorem mem_supp {x : Bits r} {e : Fin r} : e ∈ supp x ↔ x e ≠ 0 := by
  simp [supp,binarySupport]

@[simp] theorem ind_supp (x : Bits r) : ind (supp x) = x :=
  PowerLocator.supportWord_binarySupport x

@[simp] theorem supp_ind (F : Edges r) : supp (ind F) = F :=
  PowerLocator.support_supportWord F

@[simp] theorem point_same (u : Fin n) : point u u = 1 := by simp [point]

theorem point_ne {u v : Fin n} (h : u ≠ v) : point u v = 0 := by
  simp [point,h.symm]

@[simp] theorem supp_point (u : Fin n) : supp (point u) = {u} := by
  ext v
  by_cases hv : v = u
  · simp [hv]
  · simp [point_ne (Ne.symm hv),hv]

theorem supp_add (x y : Bits r) : supp (x+y) ⊆ supp x ∪ supp y := by
  intro i
  simp
  grind

theorem wt_add (x y : Bits r) : wt (x+y) ≤ wt x + wt y :=
  (Finset.card_le_card (supp_add x y)).trans (Finset.card_union_le _ _)

@[simp] theorem wt_point (e : Fin r) : wt (point e) = 1 := by simp [wt]

theorem add_self (x : Bits n) : x+x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

theorem add_eq_zero {x y : Bits n} : x+y = 0 ↔ x = y := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (add_self y).symm)
  · rintro rfl
    exact add_self x

theorem wt_pos {x : Bits n} (h : x ≠ 0) : 0 < wt x := by
  apply Finset.card_pos.mpr
  by_contra hn
  apply h
  funext i
  by_contra hi
  exact hn ⟨i,mem_supp.mpr hi⟩

theorem Joins.swap {u v : Fin n} {e : Fin r} (h : Joins D e u v) : Joins D e v u :=
  ⟨h.1.symm,h.2.trans (add_comm _ _)⟩

theorem Joins.ends {u v : Fin n} {e : Fin r} (h : Joins D e u v) :
    supp (D.col e) = {u,v} := by
  rw [h.2]
  ext i
  by_cases h1 : i = u
  · subst i
    simp [point_ne h.1.symm]
  by_cases h2 : i = v
  · subst i
    simp [point_ne h.1]
  simp [h1,h2,point_ne (Ne.symm h1),point_ne (Ne.symm h2)]

theorem Joins.mem {u v : Fin n} {e : Fin r} (h : Joins D e u v) (i : Fin n) :
    D i e ≠ 0 ↔ i = u ∨ i = v := by
  change D.col e i ≠ 0 ↔ _
  rw [← mem_supp,h.ends]
  simp

theorem Incidence.other (hD : Incidence D) (e : Fin r) {u : Fin n} (h : D u e ≠ 0) :
    ∃ v, Joins D e u v := by
  obtain ⟨v,w,hw⟩ := hD e
  rcases (hw.mem u).mp h with rfl|rfl
  · exact ⟨_,hw⟩
  · exact ⟨_,hw.swap⟩

theorem Incidence.two (hD : Incidence D) (e : Fin r) : (supp (D.col e)).card = 2 := by
  obtain ⟨u,v,h⟩ := hD e
  simp [h.ends,h.1]

theorem boundary (D : Mat n r) (F : Edges r) (u : Fin n) :
    D.mulVec (ind F) u = ((inc D F u).card : ZMod 2) := by
  rw [inc,← Finset.sum_boole]
  simp only [Matrix.mulVec,dotProduct,ind,PowerLocator.supportWord,
    mul_ite,mul_one,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rcases ResidualChecks.binaryScalar_cases (D u e) with h|h <;> simp [h]

theorem even_iff (D : Mat n r) (F : Edges r) :
    EvenSet D F ↔ ∀ u, 2 ∣ (inc D F u).card := by
  rw [EvenSet,funext_iff]
  simp only [boundary,Pi.zero_apply,ZMod.natCast_eq_zero_iff]

theorem even_subset {F : Edges r} (hF : F.Nonempty) (h : EvenSet D F) :
    ∃ S ⊆ F, Circuit D S := by
  let U := F.powerset.filter fun S => S.Nonempty ∧ EvenSet D S
  have hU : F ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,hF,h⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_min_image U Finset.card ⟨F,hU⟩
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp h1
  refine ⟨S,hs,h2,h3,?_⟩
  intro T ht hn he
  exact Finset.eq_of_subset_of_card_le ht (hm T (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (ht.trans hs),hn,he⟩))

theorem Girth.lower {g : ℕ} (hg : Girth D g) {x : Bits r} (hx : x ≠ 0)
    (hk : D.mulVec x = 0) : g ≤ wt x := by
  obtain ⟨S,hS,h⟩ := even_subset (D := D) (Finset.card_pos.mp (wt_pos hx))
    (by rw [EvenSet,ind_supp,hk])
  exact (hg.1 S h).trans (Finset.card_le_card hS)

theorem Girth.pos {g : ℕ} (hg : Girth D g) : 0 < g := by
  obtain ⟨S,hS,rfl⟩ := hg.2
  exact Finset.card_pos.mpr hS.1

end
end PaperMath.Graph
