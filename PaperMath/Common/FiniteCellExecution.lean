module

public import PaperMath.Appendix.C2

/-! A common finite interface to the actual C.2 construction, including the
zero-observation singleton case. Only the response law receives the truth. -/
@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical
universe u
variable {ι : Type u} [Fintype ι]

structure FiniteCellExecution (D : Set (ι → ZMod 2)) (riskBound callBound : ℝ) where
  Sample : Type u
  [sampleFintype : Fintype Sample]
  law : (ι → ZMod 2) → Sample → ℝ
  output : Sample → (ι → ZMod 2)
  calls : Sample → ℕ
  cap : ℕ
  law_nonneg : ∀ x s, 0 ≤ law x s
  law_sum : ∀ x, ∑ s, law x s = 1
  calls_cap : ∀ s, calls s ≤ cap
  risk : ∀ x ∈ D, (∑ s, law x s * if output s = x then 0 else 1) ≤ riskBound
  expected_calls : ∀ x ∈ D, (∑ s, law x s * (calls s : ℝ)) ≤ callBound

attribute [instance] FiniteCellExecution.sampleFintype

namespace FiniteCellExecution

def callBound (r R : ℕ) (t0 L : ℝ) : ℝ :=
  (2 ^ 34 : ℝ) * (t0 * L + (r : ℝ) * Real.log ((r : ℝ) + 1) + (r : ℝ) * L / (R : ℝ) ^ 3)

theorem exists_of_uniform_tau (D : Set (ι → ZMod 2)) (hD : D.Nonempty)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hrR : Fintype.card ι ≤ R) {delta t0 : ℝ} (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta))
    (htau : ∀ z ∈ D, tau z D ≤ t0) :
    Nonempty (FiniteCellExecution D (delta / (m : ℝ))
      (callBound (Fintype.card ι) R t0 (Real.log (1 / delta)))) := by
  obtain ⟨z, hz⟩ := hD
  have ht00 : 0 ≤ t0 := (tau_nonneg z D).trans (htau z hz)
  obtain ⟨hs, _, hLpos⟩ := C2.confidence_parameters hR hm hd hL
  have hB : 0 ≤ callBound (Fintype.card ι) R t0 (Real.log (1 / delta)) := by
    unfold callBound
    have hlog : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (Fintype.card ι) (α := ℝ)])
    have hLL : 0 ≤ Real.log (1 / delta) := by linarith
    positivity
  by_cases hsub : D.Subsingleton
  · refine ⟨{
      Sample := ULift.{u} Unit
      sampleFintype := inferInstance
      law := fun _ _ => 1
      output := fun _ => z
      calls := fun _ => 0
      cap := 0
      law_nonneg := fun _ _ => by norm_num
      law_sum := fun _ => by simp
      calls_cap := fun _ => by rfl
      risk := ?_
      expected_calls := ?_ }⟩
    · intro x hx
      have hzx : z = x := hsub hz hx
      simp only [hzx, ite_true, mul_zero, Finset.sum_const_zero]
      exact hs.le
    · intro x hx
      simpa using hB
  · have hc : ∀ z ∈ D, ∃ a : ι → ℝ, IsCertificate z D a ∧ certificateMass a ≤ t0 := by
      intro z hz
      exact ⟨optimalCertificate z D, (optimalCertificate_spec z D).1, htau z hz⟩
    obtain ⟨F, cap, hn, hsum, hcap, hperf⟩ :=
      C2.appendix_C2 D hsub p hp hR hm hmR hrR hd hL hc (w := 1) (by norm_num)
    refine ⟨{
      Sample := C2.StageTape D (C2.verificationHeight (C2.attemptCount R) (delta / m))
          (C2.majoritySamples ((Fintype.card ι : ℝ) + 1)) (C2.attemptCount R)
          (C2.majoritySamples (4 * (Fintype.card ι : ℝ) / (delta / m)))
      sampleFintype := inferInstance
      law := fun x => C2.stageLaw F x _ _ _
      output := C2.stageOutcome D p _ _ _ _
      calls := C2.stageCalls D p _ _ _ _
      cap := cap
      law_nonneg := hn
      law_sum := hsum
      calls_cap := hcap
      risk := fun x hx => (hperf x hx).2.2.1
      expected_calls := ?_ }⟩
    intro x hx
    simpa only [callBound, one_mul, mul_one] using (hperf x hx).2.2.2

end FiniteCellExecution
end
end PaperMath
