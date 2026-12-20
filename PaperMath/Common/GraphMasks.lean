module

public import PaperMath.Common.GraphCombine
public import PaperMath.Common.GraphBoundaryRows

/-! L.18. Every past mask acts on the zero-extended earlier prefix. Full rank, the recursive extension step, and subtraction of the public offset. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
variable {m : ℕ} (T : System m r)

def pastWord (x : World m r → ZMod 2) (j : Fin m) : World m r → ZMod 2 :=
  fun i => if (time m r i).val < j.succ.val then x i else 0

theorem System.offset_eq (x : World m r → ZMod 2) (j : Fin m) (k : Fin (T.rows j)) :
    pastContribution (time m r) j.succ.val (T.records.row ⟨j,k⟩) x =
      (T.mask j).mulVec (pastWord x j) k := by
  unfold pastContribution Matrix.mulVec dotProduct pastWord
  apply Finset.sum_congr rfl
  rintro (u|⟨l,i⟩) _
  · simp [Matrix.row,System.records,time,Calibration.stage]
  · by_cases hl : l < j
    · simp [Matrix.row,System.records,ne_of_lt hl,hl]
    · have ho : ¬(time m r (.inr (l,i))).val < j.succ.val := fun h => hl (Nat.lt_of_succ_lt_succ h)
      rw [ite_eq_right ho,ite_eq_right ho,mul_zero]

theorem System.equation_L18 (x : World m r → ZMod 2) (j : Fin m) :
    (fun k => T.records.mulVec x ⟨j,k⟩) =
      (T.Q j).mulVec (fun i => x (.inr (j,i))) + (T.mask j).mulVec (pastWord x j) := by
  funext k
  rw [Pi.add_apply,← T.offset_eq]
  exact sub_eq_iff_eq_add.mp (T.remove_offset x x j k (fun _ _ => rfl))

theorem System.extend_step (x : World m r → ZMod 2) (j : Fin m)
    (t : Fin (T.rows j) → ZMod 2) :
    ∃ z : Bits r, (T.Q j).mulVec z + (T.mask j).mulVec (pastWord x j) = t := by
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (T.independent j).rank_matrix
  obtain ⟨z,hz⟩ := hs (t - (T.mask j).mulVec (pastWord x j))
  exact ⟨z,by rw [hz,sub_add_cancel]⟩

theorem System.all_rows :
    T.records.rank = ∑ j, T.rows j ∧
    LinearIndependent (ZMod 2) T.records.row ∧ Function.Surjective T.records.mulVec := by
  have hh : (∑ k : Fin (m+1), Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace T.records) (time m r) k.val)) = T.records.rank := by
    refine Eq.trans ?_ (A1_dimension_sum T.records (time m r))
    exact Fin.sum_univ_eq_sum_range (fun k => Module.finrank (ZMod 2)
      (stageKnowledge (rowSpace T.records) (time m r) k)) (m+1)
  have hsum : (∑ j, T.rows j) = T.records.rank := by
    rw [← T.dim_sum]
    refine Eq.trans ?_ hh
    exact Finset.sum_congr rfl fun j _ => by rw [T.knowledge j]
  clear hh
  have hh := hsum
  have hr : T.records.rank = Fintype.card T.Rows := by
    rw [← hh]
    simp [System.Rows,Fintype.card_sigma]
  refine ⟨hh.symm,?_,Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  exact hr.symm.trans T.records.rank_eq_finrank_span_row

theorem Family.masked_recovery (F : Family m r) (P : F.Checks)
    (x : World m r → ZMod 2) (j : Fin m) :
    (F.combine P j).mulVec (fun a => F.record.records.mulVec x ⟨j,a⟩) -
      (F.combine P j * F.past j).mulVec (pastWord x j) =
      (P j).H.mulVec (fun i => x (.inr (j,i))) := by
  have he : (fun a : Fin (F.basis j).rows => F.record.records.mulVec x ⟨j,a⟩) =
      (F.basis j).Q.mulVec (fun i => x (.inr (j,i))) + (F.past j).mulVec (pastWord x j) :=
    F.record.equation_L18 x j
  rw [he,Matrix.mulVec_add,← Matrix.mulVec_mulVec,
    F.combine_eq,← Matrix.mulVec_mulVec]
  exact add_sub_cancel_right _ _

theorem Family.selected_checks (F : Family m r) :
    ∃ P : F.Checks, ∀ j,
      ∃ (B : Complete.PowerRows (F.vertices j) (F.girth j - 1))
        (e : Fin (P j).bits ↪ Fin ((F.girth j - 1)*BCH.ell (F.vertices j))),
        (P j).H = (powerMatrix B * F.graph j).submatrix e id ∧
        (P j).H = F.combine P j * (F.basis j).Q ∧
        (∀ c x, x ∈ Correction.cell (P j).H c →
          IsCertificate x (Correction.cell (P j).H c) (fun _ => 1/(F.girth j:ℝ))) := by
  choose B P e he using fun j =>
    appendix_L2_rows (F.high j).2.1.1.1 (F.high j).2.1.2.2.2.2
  exact ⟨P,fun j => ⟨B j,e j,(he j).1,F.combine_eq P j,(he j).2.2.2⟩⟩

end
end PaperMath.Graph
