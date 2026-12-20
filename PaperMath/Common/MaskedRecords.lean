module

public import PaperMath.Common.LinearStageLessons

/-! Block lower-triangular records (F.33 and Appendix N). A past mask
may be arbitrary and different at every stage. The current row space
is recovered as a subspace, not just by its dimension. -/
@[expose] public section
namespace PaperMath.Masked
noncomputable section
open scoped Classical
variable {m r : ℕ} {κ : Type*}

abbrev Pos (m r : ℕ) := Fin m × Fin r
abbrev stage : Pos m r → Fin m := Prod.fst
abbrev Block (r : ℕ) (j : Fin m) := {i : Pos m r // (stage i).val = j.val}
abbrev Rows (m : ℕ) (κ : Type*) := Σ _j : Fin m, κ
abbrev Mask (m r : ℕ) (κ : Type*) := Fin m → Matrix κ (Pos m r) (ZMod 2)

def coord (r : ℕ) (j : Fin m) : Block r j ≃ Fin r where
  toFun i := i.val.2
  invFun a := ⟨(j,a),rfl⟩
  left_inv := by
    rintro ⟨⟨k,a⟩,hk⟩
    obtain rfl : k = j := Fin.ext hk
    rfl
  right_inv _ := rfl

theorem width (j : Fin m) : stageWidth (stage (r := r)) j = r :=
  (Fintype.card_congr (coord r j)).trans (Fintype.card_fin r)

theorem card : Fintype.card (Pos m r) = m*r := by simp [Pos]

variable (H : Matrix κ (Fin r) (ZMod 2)) (P : Mask m r κ)

def current (j : Fin m) : Matrix κ (Block r j) (ZMod 2) :=
  fun k i => H k (coord r j i)

def records : Matrix (Rows m κ) (Pos m r) (ZMod 2) :=
  fun t i => if i.1 = t.1 then H t.2 i.2 else if i.1 < t.1 then P t.1 t.2 i else 0

theorem supported (j : Fin m) (k : κ) :
    (records H P).row ⟨j,k⟩ ∈ prefixSupport stage (j.val+1) := by
  intro i hi
  change j.val + 1 ≤ i.1.val at hi
  have he : i.1 ≠ j := by omega
  have hl : ¬ i.1 < j := by omega
  simp [Matrix.row,records,he,hl]

theorem restriction (j : Fin m) (k : κ) :
    currentRestriction stage j.val ((records H P).row ⟨j,k⟩) = (current H j).row k := by
  funext i
  have hi : i.val.1 = j := Fin.ext i.property
  change records H P ⟨j,k⟩ i.val = H k i.val.2
  simp only [records,hi,ite_true]

theorem known (j : Fin m) (k : κ) :
    (records H P).row ⟨j,k⟩ ∈ prefixKnowledge (rowSpace (records H P)) stage (j.val+1) :=
  ⟨Submodule.subset_span ⟨⟨j,k⟩,rfl⟩,supported H P j k⟩

theorem contained (j : Fin m) :
    rowSpace (current H j) ≤ stageKnowledge (rowSpace (records H P)) stage j.val := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,known H P j k,restriction H P j k⟩

theorem current_independent (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    LinearIndependent (ZMod 2) (current H j).row := by
  let e := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (coord r j)
  exact hi.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

variable [Fintype κ]

theorem independent (hi : LinearIndependent (ZMod 2) H.row) :
    LinearIndependent (ZMod 2) (records H P).row := by
  apply LinearStageLessons.lifted_rows_independent stage _ (supported H P)
  intro j
  simp_rw [restriction]
  exact current_independent H hi j

theorem rank (hi : LinearIndependent (ZMod 2) H.row) :
    (records H P).rank = m * Fintype.card κ := by
  rw [(independent H P hi).rank_matrix]
  simp [Rows,Fintype.card_sigma]

theorem current_dim (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    Module.finrank (ZMod 2) (rowSpace (current H j)) = Fintype.card κ :=
  (current H j).rank_eq_finrank_span_row.symm.trans (current_independent H hi j).rank_matrix

theorem knowledge (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    stageKnowledge (rowSpace (records H P)) stage j.val = rowSpace (current H j) := by
  have hrank : (∑ a : Fin m, Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace (records H P)) stage a.val)) = (records H P).rank := by
    refine Eq.trans ?_ (A1_dimension_sum (records H P) stage)
    exact Fin.sum_univ_eq_sum_range (fun a => Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace (records H P)) stage a)) m
  have he : (∑ a : Fin m, Module.finrank (ZMod 2) (rowSpace (current H a))) =
      ∑ a : Fin m, Module.finrank (ZMod 2)
        (stageKnowledge (rowSpace (records H P)) stage a.val) := by
    rw [hrank,rank H P hi]
    simp [current_dim H hi]
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun a _ => Submodule.finrank_mono (contained H P a))).mp he j (Finset.mem_univ j)
  exact (Submodule.eq_of_le_of_finrank_le (contained H P j) heq.ge).symm

end
end PaperMath.Masked
