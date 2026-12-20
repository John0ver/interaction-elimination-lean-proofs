module

public import PaperMath.Common.TranscriptLikelihood

/-! Finite expert-tape factorization and future-success projection for B.2.
The future law may depend on both the expert tape and the entire prefix record;
no independence of future success is imposed. -/

@[expose] public section
namespace PaperMath
namespace Transcript
namespace FiniteScript
noncomputable section
open scoped Classical
variable {T E R F β : Type*}

/-- All expert bits prescribed by a fixed public script. The only varying
inputs are the expert record and its original private tape. -/
def expertCompatible {n : ℕ} (expertBit : T → E → Fin n → Bool)
    (scriptBit : Fin n → Bool) (t : T) (e : E) : Bool :=
  decide (∀ k, expertBit t e k = scriptBit k)

theorem expertCompatible_iff {n : ℕ} (expertBit : T → E → Fin n → Bool)
    (scriptBit : Fin n → Bool) (t : T) (e : E) :
    expertCompatible expertBit scriptBit t e = true ↔ ∀ k, expertBit t e k = scriptBit k := by
  simp [expertCompatible]

def alpha [Fintype E] (expertMass : E → ℝ) (compatible : T → E → Bool) (t : T) : ℝ :=
  ∑ e, expertMass e * if compatible t e then 1 else 0

theorem alpha_nonneg [Fintype E] {expertMass : E → ℝ} (he : ∀ e, 0 ≤ expertMass e)
    (compatible : T → E → Bool) (t : T) : 0 ≤ alpha expertMass compatible t := by
  apply Finset.sum_nonneg
  intro e he'
  exact mul_nonneg (he e) (by split_ifs <;> norm_num)

theorem alpha_le_one [Fintype E] {expertMass : E → ℝ} (he : ∀ e, 0 ≤ expertMass e)
    (hes : ∑ e, expertMass e = 1) (compatible : T → E → Bool) (t : T) :
    alpha expertMass compatible t ≤ 1 := by
  rw [← hes]
  apply Finset.sum_le_sum
  intro e he'
  split_ifs <;> simp [he e]

/-- B.13 is a factorization of the prefix event, not of eventual success. -/
theorem expert_factorization [Fintype E] (expertMass : E → ℝ)
    (compatible : T → E → Bool) (t : T) (mu : R → ℝ) (r : R) :
    (∑ e, expertMass e * (if compatible t e then mu r else 0)) =
      alpha expertMass compatible t * mu r := by
  rw [alpha, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  split_ifs <;> ring

def continuationMass [Fintype F] (futureMass : E → R → F → ℝ)
    (futureSuccess : E → R → F → Bool) (e : E) (r : R) : ℝ :=
  ∑ f, futureMass e r f * if futureSuccess e r f then 1 else 0

theorem continuationMass_bounds [Fintype F] {futureMass : E → R → F → ℝ}
    (hf : ∀ e r f, 0 ≤ futureMass e r f) (hfs : ∀ e r, ∑ f, futureMass e r f = 1)
    (futureSuccess : E → R → F → Bool) (e : E) (r : R) :
    0 ≤ continuationMass futureMass futureSuccess e r ∧ continuationMass futureMass futureSuccess e r ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro f hf'
    exact mul_nonneg (hf e r f) (by split_ifs <;> norm_num)
  · rw [← hfs e r]
    apply Finset.sum_le_sum
    intro f hf'
    split_ifs <;> simp [hf e r f]

/-- The actual conditional mass of full successful continuations with this
script. It retains every dependence on the expert tape and prefix. -/
def successDensity [Fintype E] [Fintype F] (expertMass : E → ℝ)
    (compatible : T → E → Bool) (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) (r : R) : ℝ :=
  ∑ e, expertMass e * if compatible t e = true ∧ survives t e r = true ∧ answer r = some truth
    then continuationMass futureMass futureSuccess e r else 0

theorem successDensity_bounds [Fintype E] [Fintype F]
    {expertMass : E → ℝ} (he : ∀ e, 0 ≤ expertMass e)
    {futureMass : E → R → F → ℝ} (hf : ∀ e r f, 0 ≤ futureMass e r f)
    (hfs : ∀ e r, ∑ f, futureMass e r f = 1)
    (compatible : T → E → Bool) (survives : T → E → R → Bool) (answer : R → Option β)
    (futureSuccess : E → R → F → Bool) (t : T) (truth : β) (r : R) :
    0 ≤ successDensity expertMass compatible survives answer futureMass futureSuccess t truth r ∧
      successDensity expertMass compatible survives answer futureMass futureSuccess t truth r ≤
        alpha expertMass compatible t := by
  constructor
  · apply Finset.sum_nonneg
    intro e he'
    apply mul_nonneg (he e)
    split_ifs
    · exact (continuationMass_bounds hf hfs futureSuccess e r).1
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro e he'
    apply mul_le_mul_of_nonneg_left _ (he e)
    by_cases h : compatible t e = true ∧ survives t e r = true ∧ answer r = some truth
    · simp only [h, ite_true]
      exact (continuationMass_bounds hf hfs futureSuccess e r).2
    · simp only [h, ite_false]
      split_ifs <;> norm_num

theorem successDensity_zero_of_answer_ne [Fintype E] [Fintype F]
    (expertMass : E → ℝ) (compatible : T → E → Bool) (survives : T → E → R → Bool)
    (answer : R → Option β) (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) (r : R) (ha : answer r ≠ some truth) :
    successDensity expertMass compatible survives answer futureMass futureSuccess t truth r = 0 := by
  simp [successDensity, ha]

/-- The finite joint law before restricting to a successful-script event. -/
def jointMass (mu : R → ℝ) (expertMass : E → ℝ) (futureMass : E → R → F → ℝ)
    (r : R) (e : E) (f : F) : ℝ := mu r * expertMass e * futureMass e r f

theorem jointMass_sum [Fintype R] [Fintype E] [Fintype F]
    (mu : R → ℝ) {expertMass : E → ℝ} (hes : ∑ e, expertMass e = 1)
    {futureMass : E → R → F → ℝ} (hfs : ∀ e r, ∑ f, futureMass e r f = 1) :
    (∑ r, ∑ e, ∑ f, jointMass mu expertMass futureMass r e f) = ∑ r, mu r := by
  simp only [jointMass, ← Finset.mul_sum, hfs, mul_one, hes]

theorem jointMass_nonneg {mu : R → ℝ} {expertMass : E → ℝ} {futureMass : E → R → F → ℝ}
    (hmu : ∀ r, 0 ≤ mu r) (he : ∀ e, 0 ≤ expertMass e) (hf : ∀ e r f, 0 ≤ futureMass e r f)
    (r : R) (e : E) (f : F) : 0 ≤ jointMass mu expertMass futureMass r e f :=
  mul_nonneg (mul_nonneg (hmu r) (he e)) (hf e r f)

/-- A successful-script subevent in the actual finite joint experiment. -/
def successfulMass (mu : R → ℝ) (expertMass : E → ℝ)
    (compatible : T → E → Bool) (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) (r : R) (e : E) (f : F) : ℝ :=
  mu r * expertMass e * futureMass e r f *
    if compatible t e = true ∧ survives t e r = true ∧ answer r = some truth ∧ futureSuccess e r f = true
    then 1 else 0

/-- The density is obtained from the actual future-inclusive successful event. -/
theorem successfulMass_projection [Fintype E] [Fintype F]
    (mu : R → ℝ) (expertMass : E → ℝ) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) (r : R) :
    (∑ e, ∑ f, successfulMass mu expertMass compatible survives answer futureMass futureSuccess t truth r e f) =
      mu r * successDensity expertMass compatible survives answer futureMass futureSuccess t truth r := by
  rw [successDensity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : compatible t e = true ∧ survives t e r = true ∧ answer r = some truth
  · simp only [successfulMass, h.1, h.2.1, h.2.2, true_and, ite_true, continuationMass,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    cases futureSuccess e r f <;> simp
    ring
  · have hn : ∀ f, ¬(compatible t e = true ∧ survives t e r = true ∧
        answer r = some truth ∧ futureSuccess e r f = true) := by
      intro f hh
      exact h ⟨hh.1, hh.2.1, hh.2.2.1⟩
    simp [successfulMass, h, hn]

def successProbability [Fintype R] [Fintype E] [Fintype F]
    (mu : R → ℝ) (expertMass : E → ℝ) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) : ℝ :=
  ∑ r, ∑ e, ∑ f, successfulMass mu expertMass compatible survives answer futureMass futureSuccess t truth r e f

def weightedSuccessProbability [Fintype R] [Fintype E] [Fintype F]
    (mu : R → ℝ) (expertMass : E → ℝ) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) (g : R → ℝ) : ℝ :=
  ∑ r, ∑ e, ∑ f, successfulMass mu expertMass compatible survives answer futureMass futureSuccess t truth r e f * g r

theorem successProbability_projection [Fintype R] [Fintype E] [Fintype F]
    (mu : R → ℝ) (expertMass : E → ℝ) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) :
    successProbability mu expertMass compatible survives answer futureMass futureSuccess t truth =
      ∑ r, mu r * successDensity expertMass compatible survives answer futureMass futureSuccess t truth r := by
  simp only [successProbability, successfulMass_projection]

theorem weightedSuccessProbability_projection [Fintype R] [Fintype E] [Fintype F]
    (mu : R → ℝ) (expertMass : E → ℝ) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β)
    (futureMass : E → R → F → ℝ) (futureSuccess : E → R → F → Bool)
    (t : T) (truth : β) (g : R → ℝ) :
    weightedSuccessProbability mu expertMass compatible survives answer futureMass futureSuccess t truth g =
      ∑ r, g r * (mu r * successDensity expertMass compatible survives answer futureMass futureSuccess t truth r) := by
  unfold weightedSuccessProbability
  apply Finset.sum_congr rfl
  intro r hr
  have h := congrArg (fun z : ℝ => z * g r)
    (successfulMass_projection mu expertMass compatible survives answer futureMass futureSuccess t truth r)
  simp only [Finset.sum_mul] at h
  simpa only [mul_comm] using h

/-- B.14: the actual future-inclusive successful-script probability is bounded
by the probability of the expert's prescribed replies on its original tape. -/
theorem successProbability_le_alpha [Fintype R] [Fintype E] [Fintype F]
    {mu : R → ℝ} (hmu : ∀ r, 0 ≤ mu r) (hmus : ∑ r, mu r ≤ 1)
    {expertMass : E → ℝ} (he : ∀ e, 0 ≤ expertMass e)
    {futureMass : E → R → F → ℝ} (hf : ∀ e r f, 0 ≤ futureMass e r f)
    (hfs : ∀ e r, ∑ f, futureMass e r f = 1)
    (compatible : T → E → Bool) (survives : T → E → R → Bool) (answer : R → Option β)
    (futureSuccess : E → R → F → Bool) (t : T) (truth : β) :
    successProbability mu expertMass compatible survives answer futureMass futureSuccess t truth ≤
      alpha expertMass compatible t := by
  rw [successProbability_projection]
  calc
    _ ≤ ∑ r, mu r * alpha expertMass compatible t := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (successDensity_bounds he hf hfs compatible survives answer futureSuccess t truth r).2 (hmu r)
    _ = (∑ r, mu r) * alpha expertMass compatible t := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * alpha expertMass compatible t :=
      mul_le_mul_of_nonneg_right hmus (alpha_nonneg he compatible t)
    _ = _ := one_mul _

/-- On the compatible retained branch, the actual execution either privately
abandons or makes the forced chosen submission. Off-script behavior is arbitrary. -/
def prefixOutcome (compatible : T → E → Bool) (survives : T → E → R → Bool)
    (answer : R → Option β) (offScript : T → E → R → Option β) (t : T) (e : E) (r : R) : Option β :=
  if compatible t e then
    match answer r with
    | none => offScript t e r
    | some b => if survives t e r then some b else none
  else offScript t e r

def prefixFailureMass [Fintype E] (expertMass : E → ℝ) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β) (offScript : T → E → R → Option β)
    (t : T) (truth : β) (r : R) : ℝ :=
  ∑ e, expertMass e * if prefixOutcome compatible survives answer offScript t e r = some truth then 0 else 1

theorem prefixFailureMass_nonneg [Fintype E] {expertMass : E → ℝ}
    (he : ∀ e, 0 ≤ expertMass e) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β) (offScript : T → E → R → Option β)
    (t : T) (truth : β) (r : R) :
    0 ≤ prefixFailureMass expertMass compatible survives answer offScript t truth r := by
  apply Finset.sum_nonneg
  intro e he'
  apply mul_nonneg (he e)
  split_ifs <;> norm_num

theorem alpha_le_failure_of_wrong_answer [Fintype E] {expertMass : E → ℝ}
    (he : ∀ e, 0 ≤ expertMass e) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β) (offScript : T → E → R → Option β)
    (t : T) (wrong truth : β) (r : R) (ha : answer r = some wrong) (hwrong : wrong ≠ truth) :
    alpha expertMass compatible t ≤ prefixFailureMass expertMass compatible survives answer offScript t truth r := by
  apply Finset.sum_le_sum
  intro e he'
  cases hc : compatible t e
  · simp only [Bool.false_eq_true, ite_false, mul_zero]
    apply mul_nonneg (he e)
    split_ifs <;> norm_num
  · simp only [ite_true, mul_one]
    have hb : prefixOutcome compatible survives answer offScript t e r ≠ some truth := by
      cases hs : survives t e r <;> simp [prefixOutcome, hc, ha, hs, hwrong]
    simp [hb]

/-- B.15 for any density supported on the same wrong chosen answer. The actual
future-success density above is such a density, without a future-independence premise. -/
theorem density_failure_comparison [Fintype E] {expertMass : E → ℝ}
    (he : ∀ e, 0 ≤ expertMass e) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β) (offScript : T → E → R → Option β)
    (t : T) (wrong truth : β) (hwrong : wrong ≠ truth) (f : R → ℝ)
    (hf1 : ∀ r, f r ≤ 1) (hfsupport : ∀ r, answer r ≠ some wrong → f r = 0) (r : R) :
    alpha expertMass compatible t * f r ≤
      prefixFailureMass expertMass compatible survives answer offScript t truth r := by
  by_cases ha : answer r = some wrong
  · have hm := mul_le_mul_of_nonneg_left (hf1 r) (alpha_nonneg he compatible t)
    simp only [mul_one] at hm
    exact hm.trans (alpha_le_failure_of_wrong_answer he compatible survives answer offScript t wrong truth r ha hwrong)
  · rw [hfsupport r ha, mul_zero]
    exact prefixFailureMass_nonneg he compatible survives answer offScript t truth r

theorem density_sum_failure_comparison [Fintype R] [Fintype E]
    {mu : R → ℝ} (hmu : ∀ r, 0 ≤ mu r) {expertMass : E → ℝ}
    (he : ∀ e, 0 ≤ expertMass e) (compatible : T → E → Bool)
    (survives : T → E → R → Bool) (answer : R → Option β) (offScript : T → E → R → Option β)
    (t : T) (wrong truth : β) (hwrong : wrong ≠ truth) (f : R → ℝ)
    (hf1 : ∀ r, f r ≤ 1) (hfsupport : ∀ r, answer r ≠ some wrong → f r = 0) :
    alpha expertMass compatible t * (∑ r, f r * mu r) ≤
      ∑ r, mu r * prefixFailureMass expertMass compatible survives answer offScript t truth r := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have h := mul_le_mul_of_nonneg_left
    (density_failure_comparison he compatible survives answer offScript t wrong truth hwrong f hf1 hfsupport r)
    (hmu r)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end
end FiniteScript
end Transcript
end PaperMath
