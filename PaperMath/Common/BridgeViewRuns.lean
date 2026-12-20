module

public import PaperMath.Common.BridgeViewTangent

/-! B.49. Compare full worlds with distinct expert tapes. A pending path is excluded from the finite success probability. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

theorem loss_correct {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (v : β) (T : QueryTree ι (PrefixTrace ι β)) :
    (T.mapOutput PrefixTrace.erase).mean p x (prefixLoss v) + T.mean p x (correct v) ≤ 1 := by
  induction T with
  | terminal w =>
    simp only [mapOutput,mean_terminal]
    cases w with
    | none => simp [prefixLoss,correct]
    | some w =>
      cases w with
      | pending => simp [prefixLoss,correct,PrefixTrace.erase]
      | chosen u K o =>
        simp only [Option.map_some,PrefixTrace.erase,prefixLoss,correct]
        split <;> norm_num
  | query i f ih =>
    simp only [mapOutput,mean_query,← Finset.sum_add_distrib,← mul_add]
    apply le_trans _ (responseMass_sum (p i) (x i)).le
    exact Finset.sum_le_sum fun b _ =>
      mul_le_of_le_one_right (responseMass_nonneg (hp i) (hp' i) _ _) (ih b)

variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (a : A) (j : Fin m) (k : ℕ)
  (H : Public ι) (o : List (ι × Bool))

def win (x : ι → ZMod 2) (e : E) : ℝ :=
  (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p
    (observedBits x) (correct (X.answer x j.val))

def noBit (x : ι → ZMod 2) (e : E) : ℝ :=
  (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p
    (observedBits x) (free (X.answer x j.val) H)

def calls (x : ι → ZMod 2) (e : E) : ℝ :=
  (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p
    (observedBits x) (used (X.blockMask j) (X.answer x j.val) H)

theorem win_bound (x : ι → ZMod 2) (e : E) :
    X.prefixError a e j k H o x + win X a j k H o x e ≤ 1 := by
  unfold Observation.Experiment.prefixError win
  rw [← X.P.actualTrace_erase]
  exact loss_correct X.nonnegative X.le_one _ _ _

theorem noBit_bound (x : ι → ZMod 2) (e : E) : noBit X a j k H o x e ≤ 1 :=
  mean_le X.nonnegative X.le_one _ _ _ _ (fun _ => free_le _ _ _)

theorem calls_bound (x : ι → ZMod 2) (e : E) : 0 ≤ calls X a j k H o x e :=
  mean_nonneg X.nonnegative X.le_one _ _ _ (used_nonneg _ _ _)

/-- Expert tapes need not agree. An empty extension of the given history
contains no new expert bits whose values need matching. -/
theorem compare (x y : ι → ZMod 2) (e f : E) (hH : completed H = j.val)
    (he : X.earlier j x = X.earlier j y) (hne : X.answer x j.val ≠ X.answer y j.val) :
    X.beforePayment a e j k H o x ≤ 1 - win X a j k H o y f := by
  have hm : X.P.Matches (X.M.mulVec x) (X.M.mulVec y) e f (fun K => K = H) H := by
    intro tail _ ht
    have hnil : tail = [] := by
      have hlen := congrArg List.length ht
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hnil]
    trivial
  have h := X.P.same_prefix_transfer a (X.M.mulVec x) (X.M.mulVec y) e f
    (X.answer x) (X.answer y) j.val k H o (observedBits x) (observedBits y)
    (X.blockMask j) (fun K => K = H) (earlier_answers X.stage X.u x y _ (X.earlier_eq j x y he))
    hne (X.blockMask_covers j x y he) hH.le hm X.low X.high
  have hu : X.beforePayment a e j k H o x ≤ X.prefixError a f j k H o y :=
    h.trans (mul_le_of_le_one_left (X.error_nonneg a f j k H o y)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  exact hu.trans (le_sub_iff_add_le.mpr (win_bound X a j k H o y f))

end ViewTest

end
end PaperMath.Bridge
