module

public import PaperMath.Common.TranscriptNoise
public import PaperMath.Common.TranscriptProtocolProbability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Realization of adaptive response trees on one infinite noise space. The
finite execution laws below are derived by evaluating actual response vectors;
no distributional consistency is assumed. -/

@[expose] public section
namespace PaperMath
namespace Transcript
noncomputable section
open scoped Classical
open MeasureTheory
namespace QueryTree
variable {ι β : Type*}

def depth : QueryTree ι β → ℕ
  | .terminal _ => 0
  | .query _ next => 1 + max (next false).depth (next true).depth

theorem depth_child_le {i : ι} {next : Bool → QueryTree ι β} {n : ℕ}
    (h : (query i next).depth ≤ n + 1) (b : Bool) : (next b).depth ≤ n := by
  simp only [depth] at h
  cases b <;> omega

/-- Execute an adaptive tree using actual fresh noise vectors. Rejected records
are represented by none. The exhaustion branch is irrelevant once depth≤n. -/
def realizeFinite (world : ι → Bool) : (n : ℕ) → QueryTree ι β → (Fin n → (ι → Bool)) → Option β
  | 0, .terminal a, _ => a
  | 0, .query _ _, _ => none
  | _n + 1, .terminal a, _ => a
  | n + 1, .query i next, w =>
      realizeFinite world n (next (Bool.xor (world i) (w 0 i))) (fun k => w k.succ)

/-- Exact actual response law on a finite noise prefix. Adaptivity is retained. -/
theorem realizeFinite_expect [Fintype ι] (p : ι → ℝ) (world : ι → Bool) (n : ℕ)
    (tree : QueryTree ι β) (hdepth : tree.depth ≤ n) (f : Option β → ℝ) :
    FiniteProductLaw.expect (TranscriptNoise.vectorWeight p)
      (fun w => f (realizeFinite world n tree w)) = tree.expect p world (fun r => f (tree.answer r)) := by
  induction n generalizing tree with
  | zero =>
    cases tree with
    | terminal a =>
      simp only [realizeFinite, answer]
      rw [FiniteProductLaw.expect_const (TranscriptNoise.vectorWeight_sum p), expect_const]
    | query i next => simp [depth] at hdepth
  | succ n ih =>
    cases tree with
    | terminal a =>
      simp only [realizeFinite, answer]
      rw [FiniteProductLaw.expect_const (TranscriptNoise.vectorWeight_sum p), expect_const]
    | query i next =>
      rw [FiniteProductLaw.expect_succ, expect_query]
      have hterm (v : ι → Bool) :
          FiniteProductLaw.expect (TranscriptNoise.vectorWeight p)
            (fun w : Fin n → (ι → Bool) => f (realizeFinite world (n + 1) (query i next) (Fin.cons v w))) =
          (next (Bool.xor (world i) (v i))).expect p world
            (fun r => f ((next (Bool.xor (world i) (v i))).answer r)) := by
        simpa only [realizeFinite, Fin.cons_zero, Fin.cons_succ] using
          ih (next (Bool.xor (world i) (v i))) (depth_child_le hdepth _) 
      simp_rw [hterm]
      exact TranscriptNoise.vectorWeight_response p world i
        (fun b => (next b).expect p world (fun r => f ((next b).answer r)))

/-- The same tree is a random variable on the common infinite noise stream. -/
def realizeStream (world : ι → Bool) (tree : QueryTree ι β) (w : ℕ → (ι → Bool)) : Option β :=
  realizeFinite world tree.depth tree (TranscriptNoise.initialSegment tree.depth w)

theorem realizeStream_integral [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (tree : QueryTree ι β) (f : Option β → ℝ) :
    (∫ w, f (realizeStream world tree w)
      ∂TranscriptNoise.streamLaw (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)) =
      tree.expect p world (fun r => f (tree.answer r)) := by
  unfold realizeStream
  exact (TranscriptNoise.integral_prefix (TranscriptNoise.vectorWeight p)
    (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)
    tree.depth (fun w => f (realizeFinite world tree.depth tree w))).trans
      (realizeFinite_expect p world tree.depth tree le_rfl f)

/-- Every output event in the actual infinite noise space has the finite tree's
proved probability. The comparison integrates unused noise components. -/
theorem realizeStream_event [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (tree : QueryTree ι β) (event : Option β → Prop) :
    (∫ w, (if event (realizeStream world tree w) then (1 : ℝ) else 0)
      ∂TranscriptNoise.streamLaw (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)) =
      tree.expect p world (fun r => if event (tree.answer r) then 1 else 0) :=
  realizeStream_integral hp hp' world tree (fun b => if event b then 1 else 0)

end QueryTree

section ArbitraryTapes
variable {ι β A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]

/-- Exact Fubini bridge for arbitrary original private tapes, including infinite
tapes. Only the usual measurability/integrability of the chosen functional is
required; no finite-tape or distributional representation premise is used. -/
theorem master_realization_integral (μA : Measure A) (μE : Measure E)
    [SFinite μA] [SFinite μE]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (trees : A → E → QueryTree ι β) (f : A → E → Option β → ℝ)
    (hf : Integrable (fun z : (A × E) × (ℕ → (ι → Bool)) =>
      f z.1.1 z.1.2 ((trees z.1.1 z.1.2).realizeStream world z.2))
      (TranscriptNoise.masterLaw μA μE (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p))) :
    (∫ z, f z.1.1 z.1.2 ((trees z.1.1 z.1.2).realizeStream world z.2)
      ∂TranscriptNoise.masterLaw μA μE (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)) =
    ∫ ae, (trees ae.1 ae.2).expect p world (fun r => f ae.1 ae.2 ((trees ae.1 ae.2).answer r))
      ∂μA.prod μE := by
  rw [TranscriptNoise.masterLaw, integral_prod _ hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ae
  simpa only using QueryTree.realizeStream_integral hp hp' world (trees ae.1 ae.2) (f ae.1 ae.2)

/-- Bounded measurable success or failure tests satisfy the bridge without an
extra integrability assumption. -/
theorem master_realization_integral_bounded (μA : Measure A) (μE : Measure E)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (world : ι → Bool) (trees : A → E → QueryTree ι β) (f : A → E → Option β → ℝ)
    (hfm : Measurable (fun z : (A × E) × (ℕ → (ι → Bool)) =>
      f z.1.1 z.1.2 ((trees z.1.1 z.1.2).realizeStream world z.2)))
    (hfb : ∀ a e b, |f a e b| ≤ 1) :
    (∫ z, f z.1.1 z.1.2 ((trees z.1.1 z.1.2).realizeStream world z.2)
      ∂TranscriptNoise.masterLaw μA μE (TranscriptNoise.vectorWeight p)
        (TranscriptNoise.vectorWeight_nonneg hp hp') (TranscriptNoise.vectorWeight_sum p)) =
    ∫ ae, (trees ae.1 ae.2).expect p world (fun r => f ae.1 ae.2 ((trees ae.1 ae.2).answer r))
      ∂μA.prod μE := by
  apply master_realization_integral μA μE hp hp' world trees f
  apply (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hfb z.1.1 z.1.2 _)

end ArbitraryTapes
namespace Protocol.Rules
variable {ι β T A E : Type*}

theorem forced_depth_le (P : Protocol.Rules ι β T A E) (a : A) (n : ℕ)
    (H : Protocol.History β) (script : List (Protocol.PublicEvent β)) (priv : List (ι × Bool)) :
    (P.forced a n H script priv).depth ≤ n := by
  induction n generalizing H script priv with
  | zero => rfl
  | succ n ih =>
    cases ha : P.agent a H priv with
    | query i =>
      simp only [forced, ha]
      split
      · simp only [QueryTree.depth]
        have h0 := ih H script (priv ++ [(i, false)])
        have h1 := ih H script (priv ++ [(i, true)])
        omega
      · simp [QueryTree.depth]
    | abandon => simp [forced, ha, QueryTree.depth]
    | stall => simp [forced, ha, QueryTree.depth]
    | sendBit b | takeExpertBit | submit b =>
      simp only [forced, ha]
      repeat' first
        | exact (ih _ _ _).trans (Nat.le_succ _)
        | (simp only [QueryTree.depth]; omega)
        | split

theorem actual_depth_le (P : Protocol.Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (target n : ℕ) (H : Protocol.History β) (priv : List (ι × Bool)) :
    (P.actual a t e truth target n H priv).depth ≤ n := by
  induction n generalizing H priv with
  | zero => rfl
  | succ n ih =>
    simp only [actual]
    split
    · simp [QueryTree.depth]
    · cases ha : P.agent a H priv with
      | query i =>
        dsimp only
        split
        · simp only [QueryTree.depth]
          have h0 := ih H (priv ++ [(i, false)])
          have h1 := ih H (priv ++ [(i, true)])
          omega
        · simp [QueryTree.depth]
      | abandon => simp [QueryTree.depth]
      | stall => simp [QueryTree.depth]
      | sendBit b | takeExpertBit | submit b =>
        dsimp only
        repeat' first
          | exact (ih _ _).trans (Nat.le_succ _)
          | (simp only [QueryTree.depth]; omega)
          | split

end Protocol.Rules
end
end Transcript
end PaperMath
