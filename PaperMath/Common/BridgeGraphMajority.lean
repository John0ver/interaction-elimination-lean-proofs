module

public import PaperMath.Common.BridgeLimitedSingle
public import PaperMath.Common.GraphBaseline

/-! L.17. A fixed incidence row lesson and a record-free majority experiment with pointwise fees. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution BSC BoundedBlock


/-- The fixed rows are exactly those of S, including the case of no rows.
The majority rule after this label has constant length in every world. -/
theorem majority_rows {ι ρ κ : Type} [Fintype ι] [Fintype κ] (W : Workflow ι ρ 1)
    (S : Matrix κ ι (ZMod 2)) (hs : rowSpace S ≤ rowSpace W.M)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    (hp : W.w * W.L ≤ 2 * W.γ) :
    let t := samples (Fintype.card ι) W.δ
    let v := (Fintype.card ι:ℝ) * t
    v ≤ 56 * Fintype.card ι * W.L ∧ W.w * v ≤ 112 * W.γ * Fintype.card ι ∧
    ∃ Q : Strategy W (κ → ZMod 2), (∀ x, Q.encode (W.M.mulVec x) = S.mulVec x) ∧
      Q.width = Fintype.card κ ∧ Q.Safe ∧ Q.Capped v ∧
      Q.fees ∈ (Limited.family W v).linear ∧
      ∀ x b, Q.fees x b = W.γ * Fintype.card κ + W.w * v := by
  let t := samples (Fintype.card ι) W.δ
  let v := (Fintype.card ι:ℝ) * t
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (by have := W.large; omega : 0 < Fintype.card ι)
  have he := coordinate_error_bound W.large W.δpos hL
  have hh := mul_le_mul_of_nonneg_left (he.1.trans he.2) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hh
  have ht := (samples_bounds W.large W.δpos hL).2.2
  have hv : v ≤ 56 * Fintype.card ι * W.L := by
    unfold v t Workflow.L
    linarith only [mul_le_mul_of_nonneg_left (ht.1.trans ht.2) hn.le]
  have hw : W.w * v ≤ 112 * W.γ * Fintype.card ι := by
    linarith only [mul_le_mul_of_nonneg_left hv W.wpos.le,mul_le_mul_of_nonneg_right hp hn.le]
  obtain ⟨d,hd⟩ := Single.factor W S hs
  let P := fun _ : κ → ZMod 2 => Program.majority ι t
  let Q := Single.strategy W d P
  have hc : Q.Capped v := Single.capped W P d (fun _ => Program.cap_majority _)
  have hq : Q.Safe := by
    intro b x
    rw [show Q = Single.strategy W d P from rfl,Single.eval]
    unfold P
    rw [Program.majority_eval]
    have he' := wordObservationLaw_error W.p (fun i => by linarith [(W.noise i).1])
      (fun i => (W.noise i).2) t (samples_pos _ _) x
    refine le_trans (le_trans ?_ he') hh
    apply Finset.sum_le_sum
    intro u _
    by_cases hy : binaryMajorityWord u = x <;> simp [Strategy.failure,hy]
  let B : Q.Linear := {
    index := κ
    S := S
    legal := hs
    only := fun x y h => (hd x).trans (h.trans (hd y).symm)
    read := id
    values := hd }
  refine ⟨hv,hw,Q,hd,rfl,hq,hc,Limited.linear Q hq B hc,?_⟩
  intro x b
  rw [avg_fee,show Q = Single.strategy W d P from rfl,Single.eval]
  unfold P
  rw [Program.majority_eval]
  simp only [calls,← Finset.sum_mul,wordObservationLaw_sum,one_mul,Nat.cast_mul]
  rfl

end
end PaperMath.Bridge
