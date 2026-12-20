module

public import PaperMath.Common.FiniteConditionalEntropy
public import PaperMath.Appendix.A2

@[expose] public section
namespace PaperMath
namespace RetainedAccounting
noncomputable section
open scoped Classical
open FiniteConditioning
variable {Ω α ι : Type*} [Fintype Ω] [Fintype α] [Fintype ι]

omit [Fintype Ω] [Fintype α] in
/-- The source retained-pair inequalities construct a certificate; they are
not a hypothesis about its optimum or its expected cost. -/
theorem tau_le_scaled_calls (z : ι → ZMod 2) (D : Set (ι → ZMod 2))
    (n : ι → ℝ) (hn : ∀ i, 0 ≤ n i) {h : ℝ} (hh : 0 < h)
    (hsep : ∀ b ∈ D, b ≠ z → h ≤ ∑ i ∈ differingCoordinates z b, n i) :
    tau z D ≤ (∑ i, n i) / h := by
  have hc : IsCertificate z D (fun i => n i / h) := by
    refine ⟨fun i => div_nonneg (hn i) hh.le, ?_⟩
    intro b hb hne
    rw [← Finset.sum_div]
    exact (one_le_div hh).mpr (hsep b hb hne)
  simpa only [certificateMass, ← Finset.sum_div] using tau_le_certificate hc

omit [Fintype α] in
theorem conditional_supported {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → (ι → ZMod 2)) (D : α → Set (ι → ZMod 2))
    (hsupp : ∀ ω, 0 < p ω → g ω ∈ D (f ω))
    (a : α) (z : ι → ZMod 2) (hz : z ∉ D a) : conditional p f g a z = 0 := by
  have hzero : marginal p (fun ω => (f ω, g ω)) (a, z) = 0 := by
    unfold marginal
    apply Finset.sum_eq_zero
    intro ω _
    by_cases he : (f ω, g ω) = (a, z)
    · obtain ⟨hf, hg⟩ := Prod.mk.inj he
      have hpzero : p ω = 0 := by
        by_contra hn
        have hmem := hsupp ω (lt_of_le_of_ne (hp ω) (Ne.symm hn))
        exact hz (by simpa only [hf, hg] using hmem)
      simp only [he, ite_true, hpzero]
    · simp only [he, ite_false]
  simp only [conditional, hzero, zero_div]

/-- The certificate term in M.3, with actual conditional kernels and actual
retained-pair call weights. -/
theorem average_certificate_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → α) (g : Ω → (ι → ZMod 2)) (D : α → Set (ι → ZMod 2))
    (n : Ω → ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hn : ∀ ω, 0 < p ω → ∀ i, 0 ≤ n ω i)
    (hsep : ∀ ω, 0 < p ω → ∀ b ∈ D (f ω), b ≠ g ω →
      h ≤ ∑ i ∈ differingCoordinates (g ω) b, n ω i) :
    (∑ a, marginal p f a * certificateExpectation (conditional p f g a) (D a)) ≤
      (∑ ω, p ω * ∑ i, n ω i) / h := by
  change (∑ a, marginal p f a * ∑ z, conditional p f g a z * tau z (D a)) ≤ _
  rw [conditional_expect hp]
  calc
    _ ≤ ∑ ω, p ω * ((∑ i, n ω i) / h) := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hz : p ω = 0
      · simp [hz]
      · have hpos := lt_of_le_of_ne (hp ω) (Ne.symm hz)
        exact mul_le_mul_of_nonneg_left
          (tau_le_scaled_calls (g ω) (D (f ω)) (n ω) (hn ω hpos) hh (hsep ω hpos)) (hp ω)
    _ = _ := by simp only [← mul_div_assoc, ← Finset.sum_div]

/-- Apply the already proved A.2 to every actual non-null posterior, then
average. Null conditioning values contribute exactly zero. -/
theorem posterior_accounting {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f : Ω → α) (g : Ω → (ι → ZMod 2)) (D : α → Set (ι → ZMod 2))
    (hD : ∀ a, 0 < marginal p f a → AdmissibleCell W (D a))
    (hsupp : ∀ ω, 0 < p ω → g ω ∈ D (f ω))
    (n : Ω → ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hn : ∀ ω, 0 < p ω → ∀ i, 0 ≤ n ω i)
    (hsep : ∀ ω, 0 < p ω → ∀ b ∈ D (f ω), b ≠ g ω →
      h ≤ ∑ i ∈ differingCoordinates (g ω) b, n ω i) :
    geometricF W ≤ 4 * ((Fintype.card ι : ℝ) -
      (∑ a, marginal p f a * finiteEntropy (conditional p f g a)) / Real.log 2 +
      (∑ ω, p ω * ∑ i, n ω i) / h) := by
  have hnorm : ∑ a, marginal p f a = 1 := (marginal_sum p f).trans hs
  have hA (a : α) : marginal p f a * geometricF W ≤
      marginal p f a * (4 * (posteriorDeficit (conditional p f g a) +
        certificateExpectation (conditional p f g a) (D a))) := by
    by_cases hz : marginal p f a = 0
    · simp [hz]
    · have hpos := lt_of_le_of_ne (marginal_nonneg hp f a) (Ne.symm hz)
      exact mul_le_mul_of_nonneg_left
        (appendix_A2 W (D a) (hD a hpos) (conditional p f g a)
          (conditional_nonneg hp f g a) (conditional_sum p f g a hz)
          (conditional_supported hp f g D hsupp a)) hpos.le
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hA a)
  have heq : (∑ a, marginal p f a * (4 * (posteriorDeficit (conditional p f g a) +
      certificateExpectation (conditional p f g a) (D a)))) =
      4 * ((Fintype.card ι : ℝ) -
        (∑ a, marginal p f a * finiteEntropy (conditional p f g a)) / Real.log 2 +
        ∑ a, marginal p f a * certificateExpectation (conditional p f g a) (D a)) := by
    simp only [posteriorDeficit, entropyBits, mul_add, mul_sub, ← mul_div_assoc]
    simp only [show ∀ (a b : ℝ), a * (4 * b) = 4 * (a * b) by intros; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul, hnorm, one_mul]
  rw [← Finset.sum_mul, hnorm, one_mul, heq] at hsum
  have hcost := average_certificate_le hp f g D n hh hn hsep
  linarith

end
end RetainedAccounting
end PaperMath
