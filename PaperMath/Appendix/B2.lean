module

public import PaperMath.Common.TranscriptFactorization
public import PaperMath.Common.TranscriptPruning

/-! B.2's bounded finite-prefix normal form. The probability comparisons are
proved from actual finite response/expert/future laws. The representation of an
arbitrary unbounded protocol and its monotone-convergence extension are separate
obligations; this module does not identify this finite model with that full claim. -/

@[expose] public section
namespace PaperMath
namespace B2
noncomputable section
open scoped Classical
open Transcript

/-- Finite data for a fixed forced public prefix. Its rules have no truth input:
world dependence enters only the BSC and conditional future laws, expert record,
and the predicate testing correctness. `survives` retains private abandonment;
an abandoned compatible retained execution produces no submission. -/
structure FinitePrefix (ι β T U E F : Type*) [Fintype U] [Fintype E] [Fintype F] where
  trees : U → QueryTree ι β
  agentMass : U → ℝ
  agent_nonneg : ∀ u, 0 ≤ agentMass u
  agent_sum : ∑ u, agentMass u = 1
  expertMass : E → ℝ
  expert_nonneg : ∀ e, 0 ≤ expertMass e
  expert_sum : ∑ e, expertMass e = 1
  scriptLength : ℕ
  expertBit : T → E → Fin scriptLength → Bool
  scriptBit : Fin scriptLength → Bool
  knowledge : (ι → Bool) → T
  truth : (ι → Bool) → β
  survives : T → E → AgentRecord trees → Bool
  offScript : T → E → AgentRecord trees → Option β
  futureMass : (ι → Bool) → E → AgentRecord trees → F → ℝ
  future_nonneg : ∀ x e r f, 0 ≤ futureMass x e r f
  future_sum : ∀ x e r, ∑ f, futureMass x e r f = 1
  futureSuccess : (ι → Bool) → E → AgentRecord trees → F → Bool

namespace FinitePrefix
variable {ι β T U E F : Type*} [Fintype U] [Fintype E] [Fintype F]

abbrev Record (M : FinitePrefix ι β T U E F) := AgentRecord M.trees

def answer (M : FinitePrefix ι β T U E F) (r : M.Record) : Option β := (M.trees r.1).answer r.2

def compatible (M : FinitePrefix ι β T U E F) : T → E → Bool :=
  FiniteScript.expertCompatible M.expertBit M.scriptBit

def alpha (M : FinitePrefix ι β T U E F) (t : T) : ℝ :=
  FiniteScript.alpha M.expertMass M.compatible t

def mu (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (x : ι → Bool) : M.Record → ℝ :=
  retainedMass M.agentMass p x M.trees

def density (M : FinitePrefix ι β T U E F) (x : ι → Bool) : M.Record → ℝ :=
  FiniteScript.successDensity M.expertMass M.compatible M.survives M.answer
    (M.futureMass x) (M.futureSuccess x) (M.knowledge x) (M.truth x)

/-- Actual successful-script mass, summed over original expert tape and future. -/
def q (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  FiniteScript.successProbability (M.mu p x) M.expertMass M.compatible M.survives M.answer
    (M.futureMass x) (M.futureSuccess x) (M.knowledge x) (M.truth x)

def weightedQ (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (x y : ι → Bool) : ℝ :=
  FiniteScript.weightedSuccessProbability (M.mu p x) M.expertMass M.compatible M.survives M.answer
    (M.futureMass x) (M.futureSuccess x) (M.knowledge x) (M.truth x)
    (fun r => (1 / 7 : ℝ) ^ (M.trees r.1).differingCalls x y r.2)

/-- Actual failure mass on the finite retained prefix experiment. -/
def prefixRisk (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (y : ι → Bool) : ℝ :=
  ∑ r : M.Record, M.mu p y r *
    FiniteScript.prefixFailureMass M.expertMass M.compatible M.survives M.answer M.offScript
      (M.knowledge y) (M.truth y) r

/-- The normalized finite law before restricting to a retained script. -/
def fullMass (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (x : ι → Bool)
    (r : M.Record) (e : E) (f : F) : ℝ :=
  FiniteScript.jointMass (agentRecordMass M.agentMass p x M.trees) M.expertMass (M.futureMass x) r e f

theorem fullMass_sum (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (x : ι → Bool) :
    (∑ r : M.Record, ∑ e : E, ∑ f : F, M.fullMass p x r e f) = 1 := by
  unfold fullMass
  rw [FiniteScript.jointMass_sum _ M.expert_sum (M.future_sum x)]
  exact agentRecordMass_sum M.agent_sum p x M.trees

theorem fullMass_nonneg (M : FinitePrefix ι β T U E F) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → Bool) (r : M.Record) (e : E) (f : F) :
    0 ≤ M.fullMass p x r e f :=
  FiniteScript.jointMass_nonneg (agentRecordMass_nonneg M.agent_nonneg hp hp' x M.trees)
    M.expert_nonneg (M.future_nonneg x) r e f

/-- The defined q is the success-event mass under the normalized full law;
using the retained submeasure introduces no conditioning or renormalization. -/
theorem q_eq_full_successProbability (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (x : ι → Bool) :
    M.q p x = FiniteScript.successProbability (agentRecordMass M.agentMass p x M.trees)
      M.expertMass M.compatible M.survives M.answer (M.futureMass x) (M.futureSuccess x)
      (M.knowledge x) (M.truth x) := by
  unfold q FiniteScript.successProbability
  apply Finset.sum_congr rfl
  intro r hr
  by_cases ha : M.answer r = none
  · simp [FiniteScript.successfulMass, ha]
  · have hm : M.mu p x r = agentRecordMass M.agentMass p x M.trees r := by
      change (if M.answer r = none then (0 : ℝ) else agentRecordMass M.agentMass p x M.trees r) = _
      simp only [ha, ite_false]
    simp only [FiniteScript.successfulMass, hm]

/-- Failure probability of the actual finite prefix rule under its original law. -/
def actualPrefixRisk (M : FinitePrefix ι β T U E F) (p : ι → ℝ) (y : ι → Bool) : ℝ :=
  ∑ r : M.Record, agentRecordMass M.agentMass p y M.trees r *
    FiniteScript.prefixFailureMass M.expertMass M.compatible M.survives M.answer M.offScript
      (M.knowledge y) (M.truth y) r

theorem prefixRisk_le_actualPrefixRisk (M : FinitePrefix ι β T U E F) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (y : ι → Bool) :
    M.prefixRisk p y ≤ M.actualPrefixRisk p y := by
  apply Finset.sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_right (retainedMass_le M.agent_nonneg hp hp' y M.trees r)
    (FiniteScript.prefixFailureMass_nonneg M.expert_nonneg M.compatible M.survives M.answer M.offScript
      (M.knowledge y) (M.truth y) r)

theorem alpha_bounds (M : FinitePrefix ι β T U E F) (t : T) :
    0 ≤ M.alpha t ∧ M.alpha t ≤ 1 :=
  ⟨FiniteScript.alpha_nonneg M.expert_nonneg M.compatible t,
    FiniteScript.alpha_le_one M.expert_nonneg M.expert_sum M.compatible t⟩

theorem density_bounds (M : FinitePrefix ι β T U E F) (x : ι → Bool) (r : M.Record) :
    0 ≤ M.density x r ∧ M.density x r ≤ 1 := by
  have h := FiniteScript.successDensity_bounds M.expert_nonneg (M.future_nonneg x)
    (M.future_sum x) M.compatible M.survives M.answer (M.futureSuccess x) (M.knowledge x) (M.truth x) r
  exact ⟨h.1, h.2.trans (M.alpha_bounds (M.knowledge x)).2⟩

theorem density_support (M : FinitePrefix ι β T U E F) (x : ι → Bool) (r : M.Record)
    (ha : M.answer r ≠ some (M.truth x)) : M.density x r = 0 :=
  FiniteScript.successDensity_zero_of_answer_ne M.expertMass M.compatible M.survives M.answer
    (M.futureMass x) (M.futureSuccess x) (M.knowledge x) (M.truth x) r ha

/-- B.10 in the actual finite-prefix model, including all future-success restrictions. -/
theorem q_le_alpha (M : FinitePrefix ι β T U E F) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → Bool) : M.q p x ≤ M.alpha (M.knowledge x) :=
  FiniteScript.successProbability_le_alpha
    (retainedMass_nonneg M.agent_nonneg hp hp' x M.trees)
    (retainedMass_sum_le M.agent_nonneg M.agent_sum hp hp' x M.trees)
    M.expert_nonneg (M.future_nonneg x) (M.future_sum x)
    M.compatible M.survives M.answer (M.futureSuccess x) (M.knowledge x) (M.truth x)

theorem alpha_pos_of_q_pos (M : FinitePrefix ι β T U E F) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → Bool) (hq : 0 < M.q p x) :
    0 < M.alpha (M.knowledge x) := hq.trans_le (M.q_le_alpha hp hp' x)

/-- Finite B.16 for the actual full-success event, with its original correlated density. -/
theorem weightedQ_le_transferred_density (M : FinitePrefix ι β T U E F) {p : ι → ℝ}
    (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8) (x y : ι → Bool) :
    M.weightedQ p x y ≤ ∑ r : M.Record, M.density x r * M.mu p y r := by
  unfold weightedQ
  rw [FiniteScript.weightedSuccessProbability_projection]
  have h := retained_sum_likelihood M.agent_nonneg hp hp' x y M.trees (M.density x)
    (fun r => (M.density_bounds x r).1)
  calc
    _ = ∑ r : M.Record, M.density x r *
        ((1 / 7 : ℝ) ^ (M.trees r.1).differingCalls x y r.2 * M.mu p x r) := by
      apply Finset.sum_congr rfl
      intro r hr
      change _ * (M.mu p x r * M.density x r) = _
      ring
    _ ≤ _ := h

/-- Finite B.15: on an x-success prefix, an expert compatible with y either
abandons or produces the same chosen answer, which is wrong in y. -/
theorem transferred_density_le_risk (M : FinitePrefix ι β T U E F) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x y : ι → Bool) (hxy : M.truth x ≠ M.truth y) :
    M.alpha (M.knowledge y) * (∑ r : M.Record, M.density x r * M.mu p y r) ≤ M.prefixRisk p y :=
  FiniteScript.density_sum_failure_comparison
    (retainedMass_nonneg M.agent_nonneg hp hp' y M.trees) M.expert_nonneg
    M.compatible M.survives M.answer M.offScript (M.knowledge y) (M.truth x) (M.truth y) hxy
    (M.density x) (fun r => (M.density_bounds x r).2) (fun r ha => M.density_support x r ha)

end FinitePrefix

/-- The two probability conclusions of B.2 in the explicitly defined finite
normal form. The only risk premise is the ordinary reliability bound in y. -/
theorem finite_scripted_prefix_comparison
    {ι β T U E F : Type*} [Fintype U] [Fintype E] [Fintype F]
    (M : FinitePrefix ι β T U E F) {p : ι → ℝ} {delta : ℝ}
    (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8) (x y : ι → Bool)
    (hxy : M.truth x ≠ M.truth y) (hrisk : M.prefixRisk p y ≤ delta) :
    M.q p x ≤ M.alpha (M.knowledge x) ∧ M.alpha (M.knowledge y) * M.weightedQ p x y ≤ delta := by
  have hp0 : ∀ i, 0 ≤ p i := by intro i; linarith [hp i]
  have hp1 : ∀ i, p i ≤ 1 := by intro i; linarith [hp' i]
  refine ⟨M.q_le_alpha hp0 hp1 x, ?_⟩
  calc
    _ ≤ M.alpha (M.knowledge y) * (∑ r : M.Record, M.density x r * M.mu p y r) :=
      mul_le_mul_of_nonneg_left (M.weightedQ_le_transferred_density hp hp' x y)
        (M.alpha_bounds (M.knowledge y)).1
    _ ≤ M.prefixRisk p y := M.transferred_density_le_risk hp0 hp1 x y hxy
    _ ≤ delta := hrisk

/-- The finite comparison with reliability imposed on the normalized actual
prefix law, rather than directly on the retained comparison submeasure. -/
theorem finite_scripted_prefix_comparison_actual
    {ι β T U E F : Type*} [Fintype U] [Fintype E] [Fintype F]
    (M : FinitePrefix ι β T U E F) {p : ι → ℝ} {delta : ℝ}
    (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8) (x y : ι → Bool)
    (hxy : M.truth x ≠ M.truth y) (hrisk : M.actualPrefixRisk p y ≤ delta) :
    M.q p x ≤ M.alpha (M.knowledge x) ∧ M.alpha (M.knowledge y) * M.weightedQ p x y ≤ delta := by
  apply finite_scripted_prefix_comparison M hp hp' x y hxy
  apply (M.prefixRisk_le_actualPrefixRisk (fun i => by linarith [hp i])
    (fun i => by linarith [hp' i]) y).trans hrisk

/-- B.10--B.11 for finite normal-form successful mass, compared against the
genuine failure probability of actual stopped trees. The structural relation
allows arbitrary off-script behavior and absorbing private abandonment; it is
not an assumed likelihood or failure inequality. -/
theorem finite_scripted_prefix_comparison_stopped_trees
    {ι β T U E F : Type*} [Fintype U] [Fintype E] [Fintype F]
    (M : FinitePrefix ι β T U E F) {p : ι → ℝ} {delta : ℝ}
    (hp : ∀ i, 1 / 8 ≤ p i) (hp' : ∀ i, p i ≤ 3 / 8) (x y : ι → Bool)
    (hxy : M.truth x ≠ M.truth y) (actual : E → U → QueryTree ι β)
    (hrel : ∀ e u, M.compatible (M.knowledge y) e = true →
      QueryTree.PrefixRelated (M.trees u) (actual e u))
    (hrisk : actualFailureProbability M.agentMass M.expertMass p y (M.truth y) actual ≤ delta) :
    M.q p x ≤ M.alpha (M.knowledge x) ∧ M.alpha (M.knowledge y) * M.weightedQ p x y ≤ delta := by
  have hp0 : ∀ i, 0 ≤ p i := by intro i; linarith [hp i]
  have hp1 : ∀ i, p i ≤ 1 := by intro i; linarith [hp' i]
  refine ⟨M.q_le_alpha hp0 hp1 x, ?_⟩
  calc
    _ ≤ M.alpha (M.knowledge y) * (∑ r : M.Record, M.density x r * M.mu p y r) :=
      mul_le_mul_of_nonneg_left (M.weightedQ_le_transferred_density hp hp' x y)
        (M.alpha_bounds (M.knowledge y)).1
    _ ≤ actualFailureProbability M.agentMass M.expertMass p y (M.truth y) actual :=
      independent_tapes_failure_comparison M.agent_nonneg M.expert_nonneg hp0 hp1 y
        M.compatible (M.knowledge y) (M.truth x) (M.truth y) hxy M.trees actual hrel
        (M.density x) (fun r => (M.density_bounds x r).2) (fun r h => M.density_support x r h)
    _ ≤ delta := hrisk

end
end B2
end PaperMath
