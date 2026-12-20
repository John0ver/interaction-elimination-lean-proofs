module

public import PaperMath.Common.CellObservationCap
public import PaperMath.Common.LinearCharges

/-! A simultaneous per-path upper bound over all initial labels and all
reachable observations. Empty cells, which are unreachable under a
correct prefix, consume no observations in the completion of the rule. -/
@[expose] public section
namespace PaperMath.LinearStageExecution
noncomputable section
open scoped Classical
universe u v
variable {ι : Type u} {ρ : Type v} [Fintype ι] {m : ℕ}
local instance stateEq : DecidableEq (ι → ZMod 2) := Classical.decEq _

def Plan.Capped {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ : ℝ} {V : Spaces stage}
    (P : Plan A stage δ V) : Prop :=
  ∀ label z, (P.recordCalls label z:ℝ) ≤
    Fintype.card ι * C2.observationRate (Fintype.card ι) (Real.log (1/δ))

theorem capped_plan_for (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : Spaces stage) (lesson : LinearStageLessons.Data A stage V)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {δ : ℝ} (hd : 0 < δ) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    ∃ P : Plan A stage δ V, P.lesson = lesson ∧ P.Capped := by
  let c := C2.observationRate (Fintype.card ι) (Real.log (1/δ))
  have hc : 0 ≤ c := C2.observationRate_nonneg hR
    ((Real.log_nonneg (by simp : (1:ℝ) ≤ Fintype.card ι + 1)).trans hL)
  have he (j : Fin m) (label : Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2)
      (y : ι → ZMod 2) :
      ∃ D : FiniteCellExecution (lesson.cell j label y) (δ / m) (Bound A stage δ j V),
        ∀ s, (D.calls s:ℝ) ≤ (stageWidth stage j:ℝ) * c := by
    by_cases hD : (lesson.cell j label y).Nonempty
    · exact FiniteCellExecution.exists_with_cap _ hD
        (fun i => p i.val) (fun i => hp i.val) hR hm hmR (hr j)
        (Fintype.card_subtype_le _) hd hL (fun z hz => (lesson.cell_tau j label y hz).le)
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
                expected_calls := fun x hx => False.elim (hD ⟨x,hx⟩) },?_⟩
      intro s
      change ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
  choose D hd' using he
  let P : Plan A stage δ V := ⟨lesson,D⟩
  refine ⟨P,rfl,?_⟩
  intro label z
  change (P.recordCalls label z:ℝ) ≤ Fintype.card ι * c
  rw [Plan.recordCalls,Nat.cast_sum,← stageWidth_sum stage, Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact hd' j (label j) (P.run label z.1 j.val) _
  · rw [Nat.cast_zero]
    positivity

theorem capped_plan (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : Spaces stage) (hV : ∀ j, V j ≤ stageKnowledge (rowSpace A) stage j.val)
    (hr : ∀ j, 1 ≤ stageWidth stage j) (hR : 16 ≤ Fintype.card ι)
    (hm : 1 ≤ m) (hmR : m ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {δ : ℝ} (hd : 0 < δ) (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ)) :
    ∃ P : Plan A stage δ V, P.Capped := by
  obtain ⟨lesson⟩ := LinearStageLessons.exists_data A stage V hV
  obtain ⟨P,_,h⟩ := capped_plan_for A stage V lesson hr hR hm hmR p hp hd hL
  exact ⟨P,h⟩

end
end PaperMath.LinearStageExecution
