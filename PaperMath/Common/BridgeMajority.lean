module

public import PaperMath.Common.BridgeTeaching
public import PaperMath.Common.BridgeWord

/-! No discussion. Every block is sampled in its own stage and no block is sampled after the first failure. The empty set of rows witnesses fixed linearity. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol GeometricStageExecution BSC BoundedBlock
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

namespace Majority
variable (W : Workflow ι ρ m)

def lesson (n : ℕ) : Teaching W Unit where
  width := 0
  encode _ := ()
  write _ := []
  parse _ := ()
  size _ := rfl
  recover _ := rfl
  plan _ _ _ := Program.majority _ n

def empty (n : ℕ) : (lesson W n).policy.Linear where
  index := Empty
  S := 0
  legal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_⟩
    exact Empty.elim i
  only _ _ _ := rfl
  read _ := 0
  values _ := by funext i; exact Empty.elim i

theorem blocks (n : ℕ) (hn : 0 < n) (x : ι → ZMod 2) :
    Stages W ((lesson W n).plan ()) x
      (fun j => stageWidth W.stage j * Real.exp (-(n:ℝ)/32))
      (fun j => (stageWidth W.stage j : ℝ) * n) := by
  intro j
  let y := currentRestriction W.stage j.val x
  let p := W.p ∘ loc W j
  change Performs (Program.majority _ n) p (observedBits y) y _ _
  constructor
  · rw [Program.majority_eval]
    have h := wordObservationLaw_error p (fun i => by
      show 0 ≤ W.p i.val
      linarith [(W.noise i.val).1]) (fun i => (W.noise i.val).2) n hn y
    refine le_trans ?_ h
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : binaryMajorityWord v = y <;> simp [wrong,hv]
  · rw [Program.majority_eval]
    simp only [calls,← Finset.sum_mul,wordObservationLaw_sum,one_mul,Nat.cast_mul]
    exact le_rfl

theorem feasible (n : ℕ) (hn : 0 < n)
    (he : (Fintype.card ι:ℝ) * Real.exp (-(n:ℝ)/32) ≤ W.δ) :
    (lesson W n).policy.Safe ∧
    ∀ x b, (lesson W n).policy.fees x b ≤ W.w * ((Fintype.card ι:ℝ) * n) := by
  have h := (lesson W n).performance (ε := fun j =>
      (stageWidth W.stage j:ℝ) * Real.exp (-(n:ℝ)/32))
    (c := fun j => (stageWidth W.stage j : ℝ) * n)
    (fun j => by positivity) (fun j => by positivity)
    (by rwa [← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum]) (blocks W n hn)
  refine ⟨h.1,fun x b => ?_⟩
  simpa only [show (lesson W n).width = 0 from rfl,Nat.cast_zero,mul_zero,zero_add,
    ← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum] using h.2 x b

theorem witness (hp : W.w * W.L ≤ 2 * W.γ)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    let P := (lesson W (samples (Fintype.card ι) W.δ)).policy
    P.Safe ∧ P.fees ∈ (classes W).linear ∧
    ∀ x b, P.fees x b ≤ 112 * W.γ * Fintype.card ι := by
  have hr : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (by have := W.large; omega : 0 < Fintype.card ι)
  have he := coordinate_error_bound W.large W.δpos hL
  have hh := mul_le_mul_of_nonneg_left (he.1.trans he.2) hr.le
  rw [mul_div_cancel₀ _ hr.ne'] at hh
  have h := feasible W _ (samples_pos _ _) hh
  refine ⟨h.1,Strategy.linear_mem _ h.1 (empty W _),fun x b => (h.2 x b).trans ?_⟩
  have hs := (samples_bounds W.large W.δpos hL).2.2
  unfold Workflow.L at hp
  linarith only [mul_le_mul_of_nonneg_left (hs.1.trans hs.2)
    (mul_nonneg W.wpos.le hr.le),mul_le_mul_of_nonneg_right hp hr.le]

theorem bounded (hp : W.Matched) (hb : ∀ j, stageWidth W.stage j ≤ 4)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    small * W.γ * Fintype.card ι ≤ (classes W).ad ∧ (classes W).ad ≤ (classes W).pre ∧
    (classes W).pre ≤ (classes W).lin ∧ (classes W).lin ≤ 112 * W.γ * Fintype.card ι := by
  let S := classes W
  have hl (f) (hf : f ∈ S.ongoing) : small * W.γ * Fintype.card ι ≤ worst f := by
    obtain ⟨T⟩ := (presented W).ongoing f hf
    exact T.bounded_lower hp.1 hb hL
  obtain ⟨_,hq,hu⟩ := witness W hp.2 hL
  obtain ⟨ha,hb'⟩ := S.equation_22 hl ⟨_,hq⟩
  exact ⟨lower ⟨_,S.initial_ongoing (S.linear_initial hq)⟩ hl,ha,hb',
    (upper (fun f hf => hl f (S.initial_ongoing (S.linear_initial hf))) hq).trans
      ((worst_le _).mpr hu)⟩

end Majority

end
end PaperMath.Bridge
