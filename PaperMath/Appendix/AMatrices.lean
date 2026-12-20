module

public import PaperMath.Appendix.A1
public import PaperMath.Appendix.AOffset

/-! Lifted records with explicit matrix blocks and a common decoding map. -/
@[expose] public section
namespace PaperMath.Filtration
noncomputable section
open scoped Classical


variable {ι ρ K : Type*} [Field K] [Fintype ι] {m : ℕ}

abbrev Past (stage : ι → Fin m) (j : ℕ) := {i // (stage i).val < j}
abbrev Here (stage : ι → Fin m) (j : ℕ) := {i // (stage i).val = j}

def past (stage : ι → Fin m) (j : ℕ) (v : ι → K) : Past stage j → K :=
  fun i => v i.val

theorem past_eq (stage : ι → Fin m) (j : ℕ) (v x : ι → K) :
    pastContribution stage j v x = dotProduct (past stage j v) (past stage j x) := by
  unfold pastContribution
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := fun i => (stage i).val < j) (by simp) (fun i => v i * x i)

theorem basis_rows {h : ℕ} {W : Submodule K (ι → K)} (b : Module.Basis (Fin h) K W) :
    let Q : Matrix (Fin h) ι K := Matrix.of fun i => (b i).val
    rowSpace Q = W ∧ Q.rank = h := by
  intro Q
  have hb := congrArg (Submodule.map W.subtype) b.span_eq
  have him : W.subtype '' Set.range b = Set.range Q.row := by
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨b i,⟨i,rfl⟩,rfl⟩
  rw [Submodule.map_span, him, Submodule.map_subtype_top] at hb
  have hr : rowSpace Q = W := hb
  refine ⟨hr,?_⟩
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank K (rowSpace Q) = h
  rw [hr,Module.finrank_eq_card_basis b,Fintype.card_fin]

/-- A.1 and A.3 with a single pair of matrices and a vector-valued
decoder on the expert record. The empty past and zero rank are allowed. -/
theorem matrices (A : Matrix ρ ι K) (stage : ι → Fin m) (j : Fin m) :
    let E := rowSpace A
    let W := stageKnowledge E stage j.val
    ∃ (n h : ℕ) (bp : Module.Basis (Fin n) K (prefixKnowledge E stage j.val))
      (bq : Module.Basis (Fin n ⊕ Fin h) K (prefixKnowledge E stage (j.val + 1)))
      (P : Matrix (Fin h) (Past stage j.val) K) (Q : Matrix (Fin h) (Here stage j.val) K)
      (D : (ρ → K) →ₗ[K] (Fin h → K)),
      (∀ i, (bq (Sum.inl i)).val = (bp i).val) ∧
      (∀ i, P.row i = past stage j.val (bq (Sum.inr i)).val) ∧
      (∀ i, Q.row i = currentRestriction stage j.val (bq (Sum.inr i)).val) ∧
      (∀ i l, j.val < (stage l).val → (bq (Sum.inr i)).val l = 0) ∧
      rowSpace Q = W ∧ Q.rank = h ∧
      (∀ x, D (A.mulVec x) =
        P.mulVec (past stage j.val x) + Q.mulVec (currentRestriction stage j.val x)) ∧
      (∀ x y, (∀ l, (stage l).val < j.val → y l = x l) →
        D (A.mulVec x) - P.mulVec (past stage j.val y) =
          Q.mulVec (currentRestriction stage j.val x)) := by
  intro E W
  obtain ⟨n,h,bp,bw,bq,hold,hnew⟩ := A1_basis_extension E stage j.val
  let v (i : Fin h) := (bq (Sum.inr i)).val
  let P : Matrix (Fin h) (Past stage j.val) K := Matrix.of fun i => past stage j.val (v i)
  let Q : Matrix (Fin h) (Here stage j.val) K := Matrix.of fun i => (bw i).val
  have hv (i : Fin h) : v i ∈ prefixKnowledge (rowSpace A) stage (j.val+1) :=
    (bq (Sum.inr i)).property
  choose d hd using fun i => exists_recordDecoder A (hv i).1
  let D := LinearMap.pi d
  have hQ (i) : Q.row i = currentRestriction stage j.val (v i) := (hnew i).symm
  have heq (x) : D (A.mulVec x) =
      P.mulVec (past stage j.val x) + Q.mulVec (currentRestriction stage j.val x) := by
    funext i
    change d i (A.mulVec x) = dotProduct (past stage j.val (v i)) (past stage j.val x) +
      dotProduct (Q.row i) (currentRestriction stage j.val x)
    rw [hd i x,hQ,lifted_value_split stage j.val (hv i).2,past_eq]
  refine ⟨n,h,bp,bq,P,Q,D,hold,fun _ => rfl,hQ,fun i l hl => (hv i).2 l hl,
    (basis_rows bw).1,(basis_rows bw).2,heq,?_⟩
  intro x y hy
  have hxy : past stage j.val y = past stage j.val x :=
    funext fun i => hy i.val i.property
  rw [heq,hxy,add_sub_cancel_left]

end
end PaperMath.Filtration
