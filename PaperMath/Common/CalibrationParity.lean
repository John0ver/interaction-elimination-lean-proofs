module

public import PaperMath.Common.CalibrationRecords

/-! F.2 and F.47. Enforce even rows by changing the calibration
coefficient alone. All earlier batch coefficients remain arbitrary. -/
@[expose] public section
namespace PaperMath.Calibration
noncomputable section
open scoped Classical
variable {r m h : ℕ} (H : Matrix (Fin h) (Fin r) (ZMod 2))
    (P : Mask m r h) (a : Coeff m h)

def even (t : Rows m h) := ∑ i, Masked.records H P t i

theorem separate (x : Pos m r → ZMod 2) (t : Rows m h) :
    (records H P a).mulVec x t =
      a t * x (.inl ()) + (Masked.records H P).mulVec (fun i => x (.inr i)) t := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type]
  rw [Finset.univ_unique,Finset.sum_singleton]
  rfl

theorem parity_iff : (records H P a).mulVec 1 = 0 ↔ a = even H P := by
  have hz (t : Rows m h) :
      (records H P a).mulVec 1 t = a t + even H P t := by
    rw [separate]
    simp [even,Matrix.mulVec_apply,dotProduct,Matrix.row]
  have h2 : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide
  exact ⟨fun he => funext fun t => (h2 _ _).mp ((hz t).symm.trans (congrFun he t)),
    fun he => funext fun t => (hz t).trans ((h2 _ _).mpr (congrFun he t))⟩

theorem all_one : (records H P (even H P)).mulVec 1 = 0 :=
  (parity_iff _ _ _).mpr rfl

theorem hidden (x : Pos m r → ZMod 2) :
    (records H P (even H P)).mulVec (x + 1) = (records H P (even H P)).mulVec x ∧
    ∀ i, (x+1) i ≠ x i := by
  rw [Matrix.mulVec_add,all_one,add_zero]
  simp

theorem no_coordinate (i : Pos m r) :
    ¬ ∃ f : (Rows m h → ZMod 2) → ZMod 2,
      ∀ x, f ((records H P (even H P)).mulVec x) = x i := by
  rintro ⟨f,hf⟩
  obtain ⟨he,hh⟩ := hidden H P 0
  apply hh i
  exact (hf (0+1)).symm.trans ((congrArg f he).trans (hf 0))

theorem remove_offset (x y : Pos m r → ZMod 2) (j : Fin m) (k : Fin h)
    (hp : ∀ i, (stage i).val < j.succ.val → y i = x i) :
    (records H P a).mulVec x ⟨j,k⟩ -
      pastContribution stage j.succ.val ((records H P a).row ⟨j,k⟩) y =
      H.mulVec (fun i => x (.inr (j,i))) k := by
  change dotProduct ((records H P a).row ⟨j,k⟩) x - _ = _
  rw [lifted_value_split stage j.succ.val (supported H P a j k),
    pastContribution_eq_of_prefix_eq stage j.succ.val _ x y hp,add_sub_cancel_left,
    restriction H P a]
  exact Fintype.sum_equiv (coord r j) _ _ (fun i => by
    obtain ⟨(_|⟨b,c⟩),hi⟩ := i
    · simp [stage] at hi
    · obtain rfl : b = j := Fin.ext (Nat.succ.inj hi)
      rfl)

theorem matched_parity (j : Fin m) (k : Fin h) :
    pastContribution stage j.succ.val ((records H P (even H P)).row ⟨j,k⟩) 1 =
      ∑ i, H k i := by
  have ht := remove_offset H P (even H P) 1 1 j k (fun _ _ => rfl)
  rw [all_one,Pi.zero_apply,zero_sub] at ht
  have hn : ∀ a : ZMod 2, -a = a := by decide
  rw [hn] at ht
  simpa [Matrix.mulVec_apply,dotProduct,Matrix.row] using ht

end
end PaperMath.Calibration
