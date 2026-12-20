module

public import PaperMath.Common.MaskedGeometry
public import PaperMath.Common.FixedPerformance

/-! An explicit lesson using precisely the recorded masked rows in
their public order. No extra knowledge of the past is sent. -/
@[expose] public section
namespace PaperMath.Masked
noncomputable section
open LinearStageExecution LinearStageLessons
open scoped Classical
variable {m r h : ℕ} (H : Matrix (Fin h) (Fin r) (ZMod 2)) (P : Mask m r (Fin h))
  (hi : LinearIndependent (ZMod 2) H.row)

def rowOrder (hi : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    Fin (Module.finrank (ZMod 2) (spaces H m j)) ≃ Fin h :=
  finCongr ((current_dim H hi j).trans (Fintype.card_fin _))

def rawLesson (hi : LinearIndependent (ZMod 2) H.row) :
    Data (records H P) stage (spaces H m) where
  lifted j a := (records H P).row ⟨j,rowOrder H hi j a⟩
  known j a := known H P j (rowOrder H hi j a)
  independent := by
    intro j
    simp_rw [restriction]
    exact (current_independent H hi j).comp _ (rowOrder H hi j).injective
  span_eq := by
    intro j
    have he (a : Fin (Module.finrank (ZMod 2) (spaces H m j))) :
        (fun i : Block r j => (records H P).row ⟨j,rowOrder H hi j a⟩ i.val) =
          (current H j).row (rowOrder H hi j a) :=
      restriction H P j (rowOrder H hi j a)
    apply congrArg (Submodule.span (ZMod 2))
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨_,(he k).symm⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨b,rfl⟩ := (rowOrder H hi j).surjective k
      exact ⟨b,he b⟩

theorem rawLabels (hi : LinearIndependent (ZMod 2) H.row)
    (x : Pos m r → ZMod 2) (j : Fin m) (a : Fin (Module.finrank (ZMod 2) (spaces H m j))) :
    (rawLesson H P hi).recordMap ((records H P).mulVec x) ⟨j,a⟩ =
      (records H P).mulVec x ⟨j,rowOrder H hi j a⟩ := by
  rw [Data.record_factorization]
  rfl

theorem remove_offset (j : Fin m) (k : Fin h) (x y : Pos m r → ZMod 2)
    (hp : ∀ i, (stage i).val < j.val → y i = x i) :
    (records H P).mulVec x ⟨j,k⟩ -
        pastContribution stage j.val ((records H P).row ⟨j,k⟩) y =
      H.mulVec (fun t => x (j,t)) k := by
  change dotProduct ((records H P).row ⟨j,k⟩) x - _ = _
  rw [lifted_value_split stage j.val (supported H P j k),
    pastContribution_eq_of_prefix_eq stage j.val _ x y hp,add_sub_cancel_left,
    restriction H P]
  exact Fintype.sum_equiv (coord r j) _ _ (fun i => by
    obtain ⟨⟨a,b⟩,ha⟩ := i
    obtain rfl : a = j := Fin.ext ha
    rfl)

theorem rawPlan (hi : LinearIndependent (ZMod 2) H.row) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hR : 16 ≤ m*r) (p : Pos m r → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {δ : ℝ} (hd : 0 < δ) (hL : Real.log (((m*r:ℕ):ℝ)+1) ≤ Real.log (1/δ)) :
    ∃ Q : Plan (records H P) stage δ (spaces H m),
      Q.lesson = rawLesson H P hi ∧ Q.Capped := by
  apply capped_plan_for _ _ _ _ _ _ hm _ p hp hd
  · rwa [card]
  · intro j
    rwa [width]
  · rwa [card]
  · rw [card]
    exact Nat.le_mul_of_pos_right _ hr

end
end PaperMath.Masked
