module

public import PaperMath.Common.MaskedLesson
public import PaperMath.Common.OneBlock

/-! F.1 and the optional extension at F.47. A separate single coordinate
precedes the equal-width batches. Each record may use arbitrary earlier
entries, as well as its own coefficient on the calibration coordinate. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open LinearStageExecution
open scoped Classical
variable {r m h : ℕ}

abbrev Pos (m r : ℕ) := Unit ⊕ Masked.Pos m r
abbrev Rows (m h : ℕ) := Masked.Rows m (Fin h)
abbrev Mask (m r h : ℕ) := Masked.Mask m r (Fin h)
abbrev Coeff (m h : ℕ) := Rows m h → ZMod 2

def stage : Pos m r → Fin (m+1)
  | .inl _ => 0
  | .inr i => i.1.succ

abbrev Block (r : ℕ) (j : Fin (m+1)) := {i : Pos m r // (stage i).val = j.val}

def first (m r : ℕ) : Block r (0 : Fin (m+1)) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.inl (),rfl⟩
  left_inv := by
    rintro ⟨(_|i),hi⟩
    · rfl
    · simp [stage] at hi
  right_inv _ := rfl

def coord (r : ℕ) (j : Fin m) : Block r j.succ ≃ Fin r where
  toFun i := by
    rcases i with ⟨(_|i),hi⟩
    · simp [stage] at hi
    · exact i.2
  invFun i := ⟨.inr (j,i),rfl⟩
  left_inv := by
    rintro ⟨(_|⟨k,i⟩),hi⟩
    · simp [stage] at hi
    · obtain rfl : k = j := Fin.ext (Nat.succ.inj hi)
      rfl
  right_inv _ := rfl

theorem card : Fintype.card (Pos m r) = 1+m*r := by simp [Pos,Masked.Pos]
theorem first_width : stageWidth (stage (r := r)) (0 : Fin (m+1)) = 1 :=
  (Fintype.card_congr (first m r)).trans (Fintype.card_unit)
theorem width (j : Fin m) : stageWidth (stage (r := r)) j.succ = r :=
  (Fintype.card_congr (coord r j)).trans (Fintype.card_fin _)

variable (H : Matrix (Fin h) (Fin r) (ZMod 2)) (P : Mask m r h) (a : Coeff m h)

def records : Matrix (Rows m h) (Pos m r) (ZMod 2) :=
  fun t => Sum.elim (fun _ => a t) ((Masked.records H P).row t)

def current (j : Fin m) : Matrix (Fin h) (Block r j.succ) (ZMod 2) :=
  fun k i => H k (coord r j i)

theorem supported (j : Fin m) (k : Fin h) :
    (records H P a).row ⟨j,k⟩ ∈ prefixSupport stage (j.succ.val+1) := by
  rintro (_|i) hi
  · simp [stage] at hi
  · change j.val + 1 + 1 ≤ i.1.val + 1 at hi
    exact Masked.supported H P j k i (by change j.val + 1 ≤ i.1.val; omega)

theorem restriction (j : Fin m) (k : Fin h) :
    currentRestriction stage j.succ.val ((records H P a).row ⟨j,k⟩) = (current H j).row k := by
  funext i
  obtain ⟨(_|⟨b,c⟩),hi⟩ := i
  · simp [stage] at hi
  · obtain rfl : b = j := Fin.ext (Nat.succ.inj hi)
    change Masked.records H P ⟨b,k⟩ (b,c) = H k c
    simp [Masked.records]

theorem known (j : Fin m) (k : Fin h) :
    (records H P a).row ⟨j,k⟩ ∈
      prefixKnowledge (rowSpace (records H P a)) stage (j.succ.val+1) :=
  ⟨Submodule.subset_span ⟨⟨j,k⟩,rfl⟩,supported H P a j k⟩

theorem contained (j : Fin m) :
    rowSpace (current H j) ≤ stageKnowledge (rowSpace (records H P a)) stage j.succ.val := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,known H P a j k,restriction H P a j k⟩

theorem reindex (j : Fin m) :
    rowSpace (current H j) =
      (rowSpace H).map (coordinateEquiv (coord r j).symm).toLinearMap := by
  unfold rowSpace
  rw [Submodule.map_span]
  apply congrArg (Submodule.span (ZMod 2))
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩

theorem current_independent (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    LinearIndependent (ZMod 2) (current H j).row := by
  let e := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (coord r j)
  exact hi.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)


theorem independent (hi : LinearIndependent (ZMod 2) H.row) :
    LinearIndependent (ZMod 2) (records H P a).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  apply Fintype.linearIndependent_iff.mp (Masked.independent H P hi) g _ t
  funext i
  have h' := congrFun hg (Sum.inr i)
  rw [Finset.sum_apply] at h' ⊢
  exact h'

theorem rank (hi : LinearIndependent (ZMod 2) H.row) :
    (records H P a).rank = m * h := by
  rw [(independent H P a hi).rank_matrix]
  simp [Rows,Masked.Rows,Fintype.card_sigma]

theorem current_dim (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    Module.finrank (ZMod 2) (rowSpace (current H j)) = h :=
  (current H j).rank_eq_finrank_span_row.symm.trans
    ((current_independent H hi j).rank_matrix.trans (Fintype.card_fin _))

def spaces (m : ℕ) : Spaces (stage (m := m) (r := r)) :=
  fun j => Fin.cases ⊥ (fun k => rowSpace (current H k)) j

theorem zero_space :
    spaces H m 0 = ⊥ := rfl

theorem succ_space (j : Fin m) :
    spaces H m j.succ = rowSpace (current H j) := by
  unfold spaces
  rw [Fin.cases_succ]

theorem knowledge (hi : LinearIndependent (ZMod 2) H.row) (j : Fin (m+1)) :
    stageKnowledge (rowSpace (records H P a)) stage j.val = spaces H m j := by
  have hl (k : Fin (m+1)) :
      spaces H m k ≤ stageKnowledge (rowSpace (records H P a)) stage k.val := by
    cases k using Fin.cases with
    | zero => rw [zero_space]; exact bot_le
    | succ k => rw [succ_space]; exact contained H P a k
  have hrank : (∑ k : Fin (m+1), Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace (records H P a)) stage k.val)) = (records H P a).rank := by
    refine Eq.trans ?_ (A1_dimension_sum (records H P a) stage)
    exact Fin.sum_univ_eq_sum_range (fun k => Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace (records H P a)) stage k)) (m+1)
  have he : (∑ k, Module.finrank (ZMod 2) (spaces H m k)) =
      ∑ k : Fin (m+1), Module.finrank (ZMod 2)
        (stageKnowledge (rowSpace (records H P a)) stage k.val) := by
    have hz : Module.finrank (ZMod 2) (spaces H m 0) = 0 := by
      rw [zero_space]; exact finrank_bot _ _
    have hs (k : Fin m) : Module.finrank (ZMod 2) (spaces H m k.succ) = h := by
      rw [succ_space,current_dim H hi]
    rw [hrank,rank H P a hi,Fin.sum_univ_succ,hz]
    rw [zero_add]
    exact (Finset.sum_congr rfl (fun k _ => hs k)).trans (by simp)
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun k _ => Submodule.finrank_mono (hl k))).mp he j (Finset.mem_univ j)
  exact (Submodule.eq_of_le_of_finrank_le (hl j) h.ge).symm

end
end PaperMath.Calibration
