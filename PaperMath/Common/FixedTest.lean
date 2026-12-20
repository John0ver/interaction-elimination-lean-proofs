module

public import PaperMath.Common.FixedCap

/-! L.35–L.36. Bind the law, decision and realized observation count to a single test and prove the bounds for each truth. -/
@[expose] public section
namespace PaperMath.FixedMass
noncomputable section
open scoped Classical
open BSC Graph
variable {ι : Type*} [Fintype ι] {D : Set (ι → ZMod 2)} {p : ι → ℝ} {T δ : ℝ}
  {h n J k : ℕ} (a : (ι → ZMod 2) → (ι → ZMod 2))

def test (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (F : Family D p h T) (n J k : ℕ) :
    Correction.Test ι where
  Sample := Run ι T h n J k
  law := fun x => runLaw a F x n J k
  output := output a D p T h n J k
  calls := calls a D p T h n J k
  pos := fun x => runLaw_nonneg a F hp x n J k
  total := fun x => runLaw_sum a F hp x n J k

def Success (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) : Prop :=
  3/4 ≤ ∑ w, wordObservationLaw p x n w * if a (binaryMajorityWord w) = x then 1 else 0

theorem success_of_sum (p : ι → ℝ) (x : ι → ZMod 2) (n : ℕ) (f : Fintype (ι → Fin n → Bool))
    (hs : 3/4 ≤ ∑ w ∈ (@Finset.univ _ f), wordObservationLaw p x n w *
      if a (binaryMajorityWord w) = x then 1 else 0) : Success a p x n := by
  apply hs.trans_eq
  apply Finset.sum_congr _ fun _ _ => rfl
  ext
  simp

theorem test_bounds (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (F : Family D p h T)
    (hh : 1 ≤ h) (x : ι → ZMod 2) (hx : x ∈ D) (ha : Success a p x n) (hk : 0 < k) (J : ℕ) :
    (test a hp F n J k).error x ≤
      3/2 * Real.exp (-(h:ℝ)) + Fintype.card ι * Real.exp (-(k:ℝ)/32) ∧
    (test a hp F n J k).mean x ≤
      3/2 * (Fintype.card ι * (n:ℝ) + (3 * 2^28 : ℝ) * T * h) +
        (1/3:ℝ)^J * (Fintype.card ι * (k:ℝ)) :=
  run_bounds a (J := J) F hp hh x hx ha hk

theorem test_limit (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (F : Family D p (Correction.height δ) T)
    (htr : T ≤ Fintype.card ι) (hr : 16 ≤ Fintype.card ι) (hd : 0 < δ) (he : δ ≤ 1/8)
    (v : (test a hp F (samples δ) (Correction.retries (Fintype.card ι))
      (Correction.fallback (Fintype.card ι) δ)).Sample) :
    ((test a hp F (samples δ) (Correction.retries (Fintype.card ι))
      (Correction.fallback (Fintype.card ι) δ)).calls v:ℝ) ≤ Correction.hardCap (Fintype.card ι) (Real.log (1/δ)) :=
  path_limit a F htr hr hd he v

def Reached (F : Family D p h T) (x : ι → ZMod 2) (n J : ℕ) (b : ℝ) : Prop :=
  let μ := visitLaw a F x n
  let y := visitOutcome a D p T h n
  (27/40:ℝ) ≤ ∑ u, μ u * C2.acceptedWhen (fun z => z=x) (y u) ∧
  (∀ j : ℕ, FiniteProductLaw.expect μ (fun w : Fin j → _ =>
    if RetryFallback.retry y j w = none then 1 else 0) ≤ (1/3:ℝ)^j) ∧
  FiniteProductLaw.expect μ (fun w : Fin J → _ =>
    (RetryFallback.attemptCalls y (fun _ => 1) J w:ℝ)) ≤ 3/2 ∧
  FiniteProductLaw.expect μ (fun w : Fin J → _ =>
    if RetryFallback.retry y J w = none then 1 else 0) ≤ b

theorem reached (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (F : Family D p h T)
    (x : ι → ZMod 2) (hx : x ∈ D) (ha : Success a p x n) {b : ℝ}
    (hb : (1/3:ℝ)^J ≤ b) : Reached a F x n J b := by
  let y := visitOutcome a D p T h n
  have h1 : RetryFallback.failureMass (visitLaw a F x n) y ≤ 1/3 :=
    visit_none_mass_le a F hp n x hx ha
  have h2 := RetryFallback.appendix_J7
    (visitLaw_nonneg a F hp x n) (visitLaw_sum a F hp x n) y h1
  exact ⟨visit_correct_mass_ge a F hp n x hx ha,fun j => (h2 j).1,(h2 J).2,(h2 J).1.trans hb⟩

end
end PaperMath.FixedMass
