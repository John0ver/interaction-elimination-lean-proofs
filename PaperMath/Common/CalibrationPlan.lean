module

public import PaperMath.Common.CalibrationVote
public import PaperMath.Common.FixedPerformance

/-! A fixed linear plan with a one-bit, unlabelled calibration
stage executed by exact majority, followed by the C.2 cell laws. -/
@[expose] public section
namespace PaperMath.LinearStageExecution
noncomputable section
open scoped Classical
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance calStateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

def Plan.Votes {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m}
    {δ : ℝ} {V : Spaces stage} (P : Plan A stage δ V) (k : Fin m) : Prop :=
  ∀ label y z, (P.execute k label y).calls z = BoundedBlock.samples m δ

theorem with_vote (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : Spaces stage) (lesson : LinearStageLessons.Data A stage V)
    (k : Fin m) (hk : stageWidth stage k = 1) (hv : V k = ⊥)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {δ : ℝ} (hd : 0 < δ) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    ∃ P : Plan A stage δ V, P.lesson = lesson ∧ P.Capped ∧ P.Votes k := by
  let c := C2.observationRate (Fintype.card ι) (Real.log (1/δ))
  have hc : 0 ≤ c := C2.observationRate_nonneg hR
    ((Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hL)
  have he (j : Fin m) (label : Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2)
      (y : ι → ZMod 2) :
      ∃ D : FiniteCellExecution (lesson.cell j label y) (δ / m) (Bound A stage δ j V),
        (∀ s, (D.calls s:ℝ) ≤ (stageWidth stage j:ℝ) * c) ∧
        (j = k → ∀ z, D.calls z = BoundedBlock.samples m δ) := by
    by_cases hj : j = k
    · subst j
      have ht : stageTau A stage k V = 1 := by
        rw [stageTau,hv,orthogonal_bot,Submodule.top_coe,tau_univ]
        change (stageWidth stage k:ℝ) = 1
        rw [hk,Nat.cast_one]
      rw [Bound,ht,hk,Nat.cast_one,one_mul]
      obtain ⟨D,hn,hd'⟩ := Calibration.vote hk (lesson.cell k label y)
        (fun i => p i.val) (fun i => hp i.val) hR hm hmR hd hL
      exact ⟨D,hd',fun _ => hn⟩
    by_cases hD : (lesson.cell j label y).Nonempty
    · obtain ⟨D,hc'⟩ := FiniteCellExecution.exists_with_cap _ hD
        (fun i => p i.val) (fun i => hp i.val) hR hm hmR (hr j)
        (Fintype.card_subtype_le _) hd hL (fun z hz => (lesson.cell_tau j label y hz).le)
      exact ⟨D,hc',fun h => (hj h).elim⟩
    · refine ⟨{ Sample := ULift.{u} Unit
                sampleFintype := inferInstance
                law := fun _ _ => 1
                output := fun _ => 0
                calls := fun _ => 0
                cap := 0
                law_nonneg := fun _ _ => by norm_num
                law_sum := fun _ => by simp
                calls_cap := fun _ => le_rfl
                risk := fun x hx => False.elim (hD ⟨x,hx⟩)
                expected_calls := fun x hx => False.elim (hD ⟨x,hx⟩) },?_,fun h => (hj h).elim⟩
      intro s
      change ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
  choose D hd' using he
  let P : Plan A stage δ V := ⟨lesson,D⟩
  refine ⟨P,rfl,?_,fun label y => (hd' k label y).2 rfl⟩
  intro label z
  change (P.recordCalls label z:ℝ) ≤ Fintype.card ι * c
  rw [Plan.recordCalls,Nat.cast_sum,← stageWidth_sum stage, Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact (hd' j (label j) (P.run label z.1 j.val)).1 _
  · rw [Nat.cast_zero]
    positivity


end
end PaperMath.LinearStageExecution

namespace PaperMath.Fees.Workflow
noncomputable section
open LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

theorem with_vote {T : ℝ} (ht : 1 ≤ T) (hp : W.Access T)
    (V : Spaces W.stage) (D : LinearStageLessons.Data W.M W.stage V)
    (k : Fin m) (hk : stageWidth W.stage k = 1) (hv : V k = ⊥)
    (hc : (∑ j, linearObjective (V j)) ≤ 4*T) :
    ∃ P : W.Scheme V, P.lesson = D ∧ P.Votes k ∧ W.Performance P T := by
  have hr : 1 ≤ Fintype.card ι := by have := W.large; omega
  obtain ⟨hm,hmR⟩ := D2.block_count_bounds W.stage W.nonempty hr
  obtain ⟨P,he,hcap,hv'⟩ := LinearStageExecution.with_vote W.M W.stage V D k hk hv
    W.nonempty W.large hm hmR W.p W.noise W.δpos hp.1
  exact ⟨P,he,hv',P.lesson.matrix_independent,P.lesson.matrix_legal,P.lesson.record_factorization,
    P.lesson.matrix_rank,hcap,P.record_risk hm,
    FixedLesson.scheme_upper P hr W.wpos.le W.γpos.le hp.2.1.2 ht hc hp.2.2⟩

end
end PaperMath.Fees.Workflow
