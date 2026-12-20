module

public import PaperMath.Common.BridgeMain
public import PaperMath.Common.FixedPerformance
public import PaperMath.Common.BridgeLimitedCells

/-! Preserve a prescribed stage matrix in the actual transcript, including the exact label and number of bits. This supplies membership without identifying an arbitrary abstract finite experiment with a protocol. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees LinearStageExecution FixedLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

variable (W : Workflow ι ρ m) {V : Spaces W.stage}

def Taught (D : LinearStageLessons.Data W.M W.stage V)
    (P : Strategy W (Rows W V → ZMod 2)) : Prop :=
  P.Safe ∧ P.width = ∑ j, Module.finrank (ZMod 2) (V j) ∧
  P.encode = D.recordMap ∧ (∀ x, P.encode (W.M.mulVec x) = D.matrix.mulVec x) ∧
  P.fees ∈ (classes W).linear ∧ P.Capped (allowance W)

theorem prescribed (D : LinearStageLessons.Data W.M W.stage V)
    (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    ∃ P : Strategy W (Rows W V → ZMod 2), Taught W D P ∧
      worst P.fees ≤ W.γ * size V + W.w * ((2^34:ℝ) *
        (W.L * mass V + W.proposal + W.L / (Fintype.card ι:ℝ)^2)) := by
  obtain ⟨P,hw,he,hu,hr,hf⟩ := (linearCells W V D).bounded hL
  have heq (x) : P.encode (W.M.mulVec x) = D.matrix.mulVec x := by
    rw [he]
    exact D.record_factorization x
  let L : P.Linear := {
    index := Rows W V
    S := D.matrix
    legal := D.matrix_legal
    only := fun x y h => (heq x).trans (h.trans (heq y).symm)
    read := id
    values := heq }
  refine ⟨P,⟨hr,hw,he,heq,P.linear_mem hr L,hu⟩,(worst_le _).mpr ?_⟩
  intro x b
  have hR : 1 ≤ Fintype.card ι := by have := W.large; omega
  rw [← sum_bound W.M W.stage V W.δ hR]
  exact hf x b

theorem taught_access (D : LinearStageLessons.Data W.M W.stage V)
    {T : ℝ} (hT : 1 ≤ T) (hp : W.Access T)
    (hv : (∑ j, linearObjective (V j)) ≤ 4 * T) :
    ∃ P : Strategy W (Rows W V → ZMod 2), Taught W D P ∧
      worst P.fees ≤ constant * W.γ * T := by
  obtain ⟨P,hP,hf⟩ := prescribed W D hp.1
  have hR : 1 ≤ Fintype.card ι := by have := W.large; omega
  exact ⟨P,hP,hf.trans (absorb hR W.wpos.le W.γpos.le hp.2.1.2 hT
    (size_nonneg V) (mass_nonneg V) ((cost_split V).le.trans hv) hp.2.2)⟩

theorem Taught.member {W : Workflow ι ρ m} {V : Spaces W.stage}
    {D : LinearStageLessons.Data W.M W.stage V} {P : Strategy W (Rows W V → ZMod 2)}
    (h : Taught W D P) : P.fees ∈ (classes W).linear := h.2.2.2.2.1

theorem Taught.capped {W : Workflow ι ρ m} {V : Spaces W.stage}
    {D : LinearStageLessons.Data W.M W.stage V} {P : Strategy W (Rows W V → ZMod 2)}
    (h : Taught W D P) : P.Capped (allowance W) := h.2.2.2.2.2

end
end PaperMath.Bridge
