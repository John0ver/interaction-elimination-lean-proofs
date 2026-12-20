module

public import PaperMath.Common.CalibrationLesson
public import PaperMath.Common.GraphBasis

/-! L.18. Block triangular records with a free calibration coefficient. The graph and even the number of selected incidence rows may vary with the stage. Only the strictly earlier part of each public mask is read. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open LinearStageExecution
variable {m : ℕ}

abbrev World (m r : ℕ) := Calibration.Pos m r
abbrev time (m r : ℕ) : World m r → Fin (m+1) := Calibration.stage

structure System (m r : ℕ) where
  rows : Fin m → ℕ
  Q : ∀ j, Mat (rows j) r
  independent : ∀ j, LinearIndependent (ZMod 2) (Q j).row
  mask : ∀ j, Matrix (Fin (rows j)) (World m r) (ZMod 2)

variable (T : System m r)

abbrev System.Rows := Σ j, Fin (T.rows j)

def System.records : Matrix T.Rows (World m r) (ZMod 2) :=
  fun t => Sum.elim (fun u => T.mask t.1 t.2 (.inl u)) (fun i =>
    if i.1 = t.1 then T.Q t.1 t.2 i.2
    else if i.1 < t.1 then T.mask t.1 t.2 (.inr i) else 0)

theorem System.supported (j : Fin m) (k : Fin (T.rows j)) :
    T.records.row ⟨j,k⟩ ∈ prefixSupport (time m r) (j.succ.val+1) := by
  rintro (u|⟨l,i⟩) hl
  · simp [time,Calibration.stage] at hl
  · change j.val + 1 + 1 ≤ l.val + 1 at hl
    have h1 : l ≠ j := by omega
    have h2 : ¬ l < j := by omega
    simp [Matrix.row,System.records,h1,h2]

theorem System.restriction (j : Fin m) (k : Fin (T.rows j)) :
    currentRestriction (time m r) j.succ.val (T.records.row ⟨j,k⟩) =
      (Calibration.current (T.Q j) j).row k := by
  funext i
  obtain ⟨(_|⟨l,a⟩),hi⟩ := i
  · simp [time,Calibration.stage] at hi
  · obtain rfl : l = j := Fin.ext (Nat.succ.inj hi)
    change T.records ⟨l,k⟩ (.inr (l,a)) = T.Q l k a
    simp [System.records]

theorem System.known (j : Fin m) (k : Fin (T.rows j)) :
    T.records.row ⟨j,k⟩ ∈ prefixKnowledge (rowSpace T.records) (time m r) (j.succ.val+1) :=
  ⟨Submodule.subset_span ⟨⟨j,k⟩,rfl⟩,T.supported j k⟩

theorem System.remove_offset (x y : World m r → ZMod 2) (j : Fin m) (k : Fin (T.rows j))
    (hp : ∀ i, (time m r i).val < j.succ.val → y i = x i) :
    T.records.mulVec x ⟨j,k⟩ -
      pastContribution (time m r) j.succ.val (T.records.row ⟨j,k⟩) y =
      (T.Q j).mulVec (fun i => x (.inr (j,i))) k := by
  change dotProduct (T.records.row ⟨j,k⟩) x - _ = _
  rw [lifted_value_split (time m r) j.succ.val (T.supported j k),
    pastContribution_eq_of_prefix_eq (time m r) j.succ.val _ x y hp,
    add_sub_cancel_left,T.restriction]
  exact Fintype.sum_equiv (Calibration.coord r j) _ _ (fun i => by
    obtain ⟨(_|⟨l,c⟩),hi⟩ := i
    · simp [Calibration.stage] at hi
    · obtain rfl : l = j := Fin.ext (Nat.succ.inj hi)
      rfl)

def System.spaces : Spaces (time m r) :=
  fun j => Fin.cases ⊥ (fun k => rowSpace (Calibration.current (T.Q k) k)) j

theorem System.zero : T.spaces 0 = ⊥ := rfl

theorem System.succ (j : Fin m) :
    T.spaces j.succ = rowSpace (Calibration.current (T.Q j) j) := by
  unfold System.spaces
  rw [Fin.cases_succ]

theorem System.dim (j : Fin m) :
    Module.finrank (ZMod 2) (T.spaces j.succ) = T.rows j := by
  rw [T.succ,Calibration.current_dim _ (T.independent j)]

theorem System.dim_zero : Module.finrank (ZMod 2) (T.spaces 0) = 0 := by
  rw [T.zero]; exact finrank_bot _ _

theorem System.dim_sum : (∑ j, Module.finrank (ZMod 2) (T.spaces j)) = ∑ j, T.rows j := by
  rw [Fin.sum_univ_succ,T.dim_zero,zero_add]
  exact Finset.sum_congr rfl fun j _ => T.dim j

theorem System.contained (k : Fin (m+1)) :
    T.spaces k ≤ stageKnowledge (rowSpace T.records) (time m r) k.val := by
  cases k using Fin.cases with
  | zero => rw [T.zero]; exact bot_le
  | succ j =>
    rw [T.succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,T.known j i,T.restriction j i⟩

theorem System.knowledge (j : Fin (m+1)) :
    stageKnowledge (rowSpace T.records) (time m r) j.val = T.spaces j := by
  have hrank : (∑ k : Fin (m+1), Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace T.records) (time m r) k.val)) = T.records.rank := by
    refine Eq.trans ?_ (A1_dimension_sum T.records (time m r))
    exact Fin.sum_univ_eq_sum_range (fun k => Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace T.records) (time m r) k)) (m+1)
  have hd (k : Fin (m+1)) := Submodule.finrank_mono (T.contained k)
  have he : (∑ k, Module.finrank (ZMod 2) (T.spaces k)) =
      ∑ k : Fin (m+1), Module.finrank (ZMod 2)
        (stageKnowledge (rowSpace T.records) (time m r) k.val) := by
    apply le_antisymm (Finset.sum_le_sum (fun k _ => hd k))
    rw [hrank,T.dim_sum]
    simpa [System.Rows,Fintype.card_sigma] using T.records.rank_le_card_height
  have ht := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun k _ => hd k)).mp he j (Finset.mem_univ j)
  exact (Submodule.eq_of_le_of_finrank_le (T.contained j) ht.ge).symm

end
end PaperMath.Graph
