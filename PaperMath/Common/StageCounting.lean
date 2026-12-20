module

public import PaperMath.Common.StageReplay
public import PaperMath.Common.StageTransfer
public import PaperMath.Common.StageEntropy

/-! B.52 pathwise. The number of stages with at least one bit is bounded
by the number of paid bits. Every observation is counted in exactly one
current-block tally. The likelihood factor gives a linear charge in N. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open Transcript.Protocol TranscriptEntropy
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}

def bitStage {β : Type*} (H : History β) (j : Fin m) : ℝ :=
  if j.val ∈ paidStages 0 H then 1 else 0

theorem bitStage_nonneg {β : Type*} (H : History β) (j : Fin m) : 0 ≤ bitStage H j := by
  unfold bitStage
  split_ifs <;> norm_num

theorem bitStage_sum {β : Type*} (H : History β) :
    ∑ j : Fin m, bitStage H j ≤ (paidLength H : ℝ) := by
  have h : (Finset.univ.filter (fun j : Fin m => j.val ∈ paidStages 0 H)).card ≤
      (paidStages 0 H).card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.ext h)
  unfold bitStage
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (h.trans (paidStages_card 0 H))

theorem observation_cost {L : ℝ} (hL : 0 < L) (n : ℕ) :
    1 ≤ (4 / L) * (n:ℝ) + Real.exp (L/2) * (1/7 : ℝ)^n := by
  by_cases h : L ≤ 4 * (n:ℝ)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hL,one_mul]
    exact h
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← exp_count,← Real.exp_add,Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_right BSC.log_seven_lt_two.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem unique_majority {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (a b : β)
    (ha : ¬ S.card ≤ 2 * (S.filter (fun y => a ≠ f y)).card)
    (hb : ¬ S.card ≤ 2 * (S.filter (fun y => b ≠ f y)).card) : a = b := by
  by_contra h
  have hs : S ⊆ (S.filter (fun y => a ≠ f y)) ∪ (S.filter (fun y => b ≠ f y)) := by
    intro y hy
    by_cases he : a = f y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,fun hb' => h (he.trans hb'.symm)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,he⟩)
  have hle := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  omega

namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

theorem tally_partition (o : List (ι × Bool)) :
    (∑ j, tally (X.blockMask j) o) = o.length := by
  induction o using List.reverseRecOn with
  | nil => simp [tally]
  | append_singleton o p ih =>
    obtain ⟨i,b⟩ := p
    simp only [tally_snoc,Finset.sum_add_distrib,ih,List.length_append,List.length_singleton]
    simp [blockMask, ← Fin.ext_iff]

theorem sum_queries (o : List (ι × Bool)) : (∑ i : ι, (countAt i o : ℝ)) = (o.length : ℝ) := by
  rw [← Nat.cast_sum]
  have h := tally_eq_sum (fun _ : ι => true) o
  simp [tally] at h
  exact congrArg Nat.cast h.symm

end Experiment
end
end PaperMath.Observation
