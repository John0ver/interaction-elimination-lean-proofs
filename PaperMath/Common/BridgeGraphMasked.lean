module

public import PaperMath.Common.BridgeGraph
public import PaperMath.Common.GraphMasks

/-! L.18 and L.23. The same joint initial matrix has the stated decoded labels and the fee with the explicit sum over the individual girths. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph
open Calibration (N)
variable {m r : ℕ} {γ : ℝ}

theorem masked_labels (F : Family m r) (P : F.Checks) (hγ : 0 < γ) :
    let W := F.job hγ
    ∀ Q : Strategy W (Rows W (F.checked P).spaces → ZMod 2),
    Taught W ((F.checked P).lesson (F.legal P)) Q →
    Q.width = ∑ j, (P j).H.rank ∧
    ∀ (x : World m r → ZMod 2) (j : Fin m) (k : (F.checked P).Idx j.succ),
      Q.encode (F.record.records.mulVec x) ⟨j.succ,k⟩ =
        (F.combine P j).mulVec (fun i => F.record.records.mulVec x ⟨j,i⟩)
          ((F.checked P).order j k) ∧
      Q.encode (F.record.records.mulVec x) ⟨j.succ,k⟩ -
        (F.combine P j * F.past j).mulVec (pastWord x j) ((F.checked P).order j k) =
        (P j).H.mulVec (fun i => x (.inr (j,i))) ((F.checked P).order j k) := by
  intro W Q hQ
  constructor
  · refine hQ.2.1.trans ((F.checked P).dim_sum.trans ?_)
    exact Finset.sum_congr rfl fun j _ => (P j).full.symm
  · intro x j k
    rw [hQ.2.2.1]
    have he := F.send P x j k
    exact ⟨he,(congrArg (fun a : ZMod 2 => a -
      (F.combine P j * F.past j).mulVec (pastWord x j) ((F.checked P).order j k)) he).trans
      (congrFun (F.masked_recovery P x j) ((F.checked P).order j k))⟩

theorem equation_L23 (F : Family m r) (P : F.Checks) (hγ : 0 < γ) :
    let W := F.job hγ
    let R := Calibration.N m r
    ∃ Q : Strategy W (Rows W (F.checked P).spaces → ZMod 2),
      Taught W ((F.checked P).lesson (F.legal P)) Q ∧
      worst Q.fees ≤ charge R γ (F.bits P) F.load (Calibration.P m r) ∧
      charge R γ (F.bits P) F.load (Calibration.P m r) ≤ upperCoeff * γ * calibrated m r := by
  let W := F.job hγ
  obtain ⟨Q,hQ,hw⟩ := prescribed W ((F.checked P).lesson (F.legal P)) (F.log hγ)
  change worst Q.fees ≤ γ * LinearStageExecution.size (F.checked P).spaces +
    γ * Graph.price (N m r) * ((2^34:ℝ) *
      (L (N m r) * LinearStageExecution.mass (F.checked P).spaces +
      RankSums.P (stageWidth (time m r)) + L (N m r) / (Fintype.card (World m r):ℝ)^2)) at hw
  rw [F.size_eq,Calibration.acq,Calibration.card] at hw
  refine ⟨Q,hQ,hw.trans ?_,?_⟩
  · have hl := L_pos F.total_pos
    have hp := price_pos F.total_pos
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_pos hγ hp).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add _ le_rfl
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_left (F.checked_mass P) hl.le
  · have hp := (F.access hγ).2.2
    change RankSums.P (stageWidth (time m r)) ≤ 64 * L (N m r) * (16*calibrated m r) at hp
    rw [Calibration.acq] at hp
    exact charge_bound F.total_pos hγ (Nat.cast_nonneg _)
      ((LinearStageExecution.mass_nonneg _).trans (F.checked_mass P))
      (calibrated_compare m F.pos).1 (F.size_mass P) hp

end
end PaperMath.Bridge
