module

public import PaperMath.Common.FinitePrefixEntropy
public import PaperMath.Common.RetainedPosteriorAccounting
public import PaperMath.Common.RetainedDistribution
public import PaperMath.Appendix.ARankSums

/-! Lemma M.1, final PDF physical pp.90--91. The event law includes the retained
and discarded branches and has an actually uniform world marginal. Conditional
laws, signature entropy and the call mean are constructed from it. No conditional
block independence, entropy bound or expected-cost conclusion is assumed. -/

@[expose] public section
namespace PaperMath
namespace RetainedAccounting
noncomputable section
open scoped Classical
open FiniteConditioning
variable {ι σ : Type*} [Fintype ι] [Fintype σ] {m : ℕ}
local instance (stage : ι → Fin m) (j : Fin m) :
    DecidableEq {i // (stage i).val = j.val} := Classical.decEq _

omit [Fintype ι] [Fintype σ] in
def blockCoordinateEquiv (stage : ι → Fin m) :
    (Σ j : Fin m, {i // (stage i).val = j.val}) ≃ ι where
  toFun u := u.2.val
  invFun i := ⟨stage i, ⟨i, rfl⟩⟩
  left_inv := by
    rintro ⟨j, i, hi⟩
    have he : stage i = j := Fin.ext hi
    subst j
    rfl
  right_inv _ := rfl

omit [Fintype σ] in
theorem sum_block_coordinates (stage : ι → Fin m) (f : ι → ℝ) :
    (∑ j : Fin m, ∑ i : {i // (stage i).val = j.val}, f i.val) = ∑ i, f i := by
  calc
    _ = ∑ u : Σ j : Fin m, {i // (stage i).val = j.val}, f u.2.val :=
      (Fintype.sum_sigma _).symm
    _ = _ := Fintype.sum_equiv (blockCoordinateEquiv stage) _ _ (fun _ => rfl)

/-- The retained conditional mean B in the statement, not an independent bound. -/
def retainedCallMean (a : EventLaw ι σ) (n : ((ι → ZMod 2) × σ) → ι → ℝ) : ℝ :=
  ∑ u, retainedLaw a u * ∑ i, n u i

/-- The conditional mean is the actual retained numerator divided by its
probability, including atoms with zero retained mass. -/
theorem retainedCallMean_eq (a : EventLaw ι σ) (n : ((ι → ZMod 2) × σ) → ι → ℝ) :
    retainedCallMean a n = (∑ u, a u true * ∑ i, n u i) / eventMass a := by
  simp only [retainedCallMean, retainedLaw, div_mul_eq_mul_div, ← Finset.sum_div]

/-- Actual block certificate expectation, averaged over the same retained law. -/
def blockCertificateMean (stage : ι → Fin m) (p : ((ι → ZMod 2) × σ) → ℝ)
    (D : ∀ j : Fin m, (σ × (ι → ZMod 2)) → Set ({i // (stage i).val = j.val} → ZMod 2)) : ℝ :=
  ∑ u, p u * ∑ j : Fin m,
    tau (currentRestriction stage j.val u.1) (D j (prefixView stage j.val u))

/-- The displayed M.3 itself, before substituting the call bound for the
certificate expectation. Every conditional distribution is induced by p. -/
theorem appendix_M1_entropy_accounting (stage : ι → Fin m)
    (p : ((ι → ZMod 2) × σ) → ℝ) (hp : ∀ u, 0 ≤ p u) (hs : ∑ u, p u = 1)
    (W : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2))
    (D : ∀ j : Fin m, (σ × (ι → ZMod 2)) → Set ({i // (stage i).val = j.val} → ZMod 2))
    (hD : ∀ j c, 0 < marginal p (prefixView stage j.val) c → AdmissibleCell (W j) (D j c))
    (hsupp : ∀ j c z, 0 < conditional p (prefixView stage j.val)
      (fun u => currentRestriction stage j.val u.1) c z → z ∈ D j c) :
    (∑ j : Fin m, geometricF (W j)) ≤ 4 * ((Fintype.card ι : ℝ) -
      (finiteEntropy p - finiteEntropy (marginal p Prod.snd)) / Real.log 2 +
      blockCertificateMean stage p D) := by
  let E (j : Fin m) := ∑ c, marginal p (prefixView stage j.val) c *
    finiteEntropy (conditional p (prefixView stage j.val)
      (fun u => currentRestriction stage j.val u.1) c)
  let T (j : Fin m) := ∑ u, p u *
    tau (currentRestriction stage j.val u.1) (D j (prefixView stage j.val u))
  have hblock (j : Fin m) : geometricF (W j) ≤
      4 * ((stageWidth stage j : ℝ) - E j / Real.log 2 + T j) := by
    have hsupp' : ∀ u, 0 < p u →
        currentRestriction stage j.val u.1 ∈ D j (prefixView stage j.val u) := by
      intro u hu
      apply hsupp j (prefixView stage j.val u) (currentRestriction stage j.val u.1)
      unfold conditional
      exact div_pos
        (hu.trans_le (mass_le_marginal hp
          (fun v => (prefixView stage j.val v, currentRestriction stage j.val v.1)) u))
        (hu.trans_le (mass_le_marginal hp (prefixView stage j.val) u))
    have h := posterior_accounting hp hs (W j) (prefixView stage j.val)
      (fun u => currentRestriction stage j.val u.1) (D j) (hD j) hsupp'
      (fun u => optimalCertificate (currentRestriction stage j.val u.1)
        (D j (prefixView stage j.val u))) (h := 1) (by norm_num)
      (fun u _ => (optimalCertificate_spec _ _).1.1)
      (fun u _ => (optimalCertificate_spec _ _).1.2)
    simpa only [div_one, T, E, tau, certificateMass, stageWidth] using h
  have hE : (∑ j, E j) = finiteEntropy p - finiteEntropy (marginal p Prod.snd) :=
    block_entropy_chain stage p hp
  have hT : (∑ j, T j) = blockCertificateMean stage p D := by
    dsimp only [T, blockCertificateMean]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hblock j)
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Nat.cast_sum, stageWidth_sum, hE, hT] using hsum

/-- The certificate expectation in M.3 is bounded by B/h using every original
retained pair's complete-cell constraints and the original coordinate partition. -/
theorem blockCertificateMean_le_calls (stage : ι → Fin m)
    (p : ((ι → ZMod 2) × σ) → ℝ) (hp : ∀ u, 0 ≤ p u)
    (D : ∀ j : Fin m, (σ × (ι → ZMod 2)) → Set ({i // (stage i).val = j.val} → ZMod 2))
    (n : ((ι → ZMod 2) × σ) → ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hn : ∀ u, 0 < p u → ∀ i, 0 ≤ n u i)
    (hsep : ∀ j u, 0 < p u → ∀ b ∈ D j (prefixView stage j.val u),
      b ≠ currentRestriction stage j.val u.1 →
      h ≤ ∑ i ∈ differingCoordinates (currentRestriction stage j.val u.1) b, n u i.val) :
    blockCertificateMean stage p D ≤ (∑ u, p u * ∑ i, n u i) / h := by
  unfold blockCertificateMean
  calc
    _ ≤ ∑ u, p u * ((∑ i, n u i) / h) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hz : p u = 0
      · simp [hz]
      · have hu := lt_of_le_of_ne (hp u) (Ne.symm hz)
        apply mul_le_mul_of_nonneg_left ?_ (hp u)
        calc
          _ ≤ ∑ j : Fin m, (∑ i : {i // (stage i).val = j.val}, n u i.val) / h := by
            apply Finset.sum_le_sum
            intro j _
            exact tau_le_scaled_calls (currentRestriction stage j.val u.1)
              (D j (prefixView stage j.val u)) (fun i => n u i.val)
              (fun i => hn u hu i.val) hh (hsep j u hu)
          _ = _ := by rw [← Finset.sum_div, sum_block_coordinates]
    _ = _ := by simp only [← mul_div_assoc, ← Finset.sum_div]

/-- M.3 after its actual certificate mean is bounded by the actual call mean/h.
The prefix entropy chain is valid for arbitrary dependent block posteriors. -/
theorem block_accounting (stage : ι → Fin m)
    (p : ((ι → ZMod 2) × σ) → ℝ) (hp : ∀ u, 0 ≤ p u) (hs : ∑ u, p u = 1)
    (W : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2))
    (D : ∀ j : Fin m, (σ × (ι → ZMod 2)) → Set ({i // (stage i).val = j.val} → ZMod 2))
    (hD : ∀ j c, 0 < marginal p (prefixView stage j.val) c → AdmissibleCell (W j) (D j c))
    (hsupp : ∀ j c z, 0 < conditional p (prefixView stage j.val)
      (fun u => currentRestriction stage j.val u.1) c z → z ∈ D j c)
    (n : ((ι → ZMod 2) × σ) → ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hn : ∀ u, 0 < p u → ∀ i, 0 ≤ n u i)
    (hsep : ∀ j u, 0 < p u → ∀ b ∈ D j (prefixView stage j.val u),
      b ≠ currentRestriction stage j.val u.1 →
      h ≤ ∑ i ∈ differingCoordinates (currentRestriction stage j.val u.1) b, n u i.val) :
    (∑ j : Fin m, geometricF (W j)) ≤ 4 * ((Fintype.card ι : ℝ) -
      (finiteEntropy p - finiteEntropy (marginal p Prod.snd)) / Real.log 2 +
      (∑ u, p u * ∑ i, n u i) / h) := by
  have he := appendix_M1_entropy_accounting stage p hp hs W D hD hsupp
  have hc := blockCertificateMean_le_calls stage p hp D n hh hn hsep
  linarith

/-- Lemma M.1, source M.2, with its original constant four and actual retained
mean B. Only signatures of positive probability on E count toward M; values
outside E need not obey this cardinality bound. -/
theorem appendix_M1 (stage : ι → Fin m) (a : EventLaw ι σ)
    (ha : ∀ u b, 0 ≤ a u b)
    (hu : ∀ x : ι → ZMod 2, (∑ s, ∑ b, a (x, s) b) = 1 / (Fintype.card (ι → ZMod 2) : ℝ))
    (hg : 0 < eventMass a) {M : ℕ}
    (hM : (Finset.univ.filter (fun s => 0 < marginal (retainedLaw a) Prod.snd s)).card ≤ M)
    (W : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2))
    (D : ∀ j : Fin m, (σ × (ι → ZMod 2)) → Set ({i // (stage i).val = j.val} → ZMod 2))
    (hD : ∀ j c, 0 < marginal (retainedLaw a) (prefixView stage j.val) c →
      AdmissibleCell (W j) (D j c))
    (hsupp : ∀ j c z, 0 < conditional (retainedLaw a) (prefixView stage j.val)
      (fun u => currentRestriction stage j.val u.1) c z → z ∈ D j c)
    (n : ((ι → ZMod 2) × σ) → ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hn : ∀ u, 0 < retainedLaw a u → ∀ i, 0 ≤ n u i)
    (hsep : ∀ j u, 0 < retainedLaw a u → ∀ b ∈ D j (prefixView stage j.val u),
      b ≠ currentRestriction stage j.val u.1 →
      h ≤ ∑ i ∈ differingCoordinates (currentRestriction stage j.val u.1) b, n u i.val) :
    (∑ j : Fin m, geometricF (W j)) ≤
      4 * (Real.logb 2 (M : ℝ) + Real.logb 2 (1 / eventMass a) + retainedCallMean a n / h) := by
  have hb := block_accounting stage (retainedLaw a) (retainedLaw_nonneg a ha)
    (retainedLaw_sum a hg) W D hD hsupp n hh hn hsep
  have he := retained_entropy_deficit_le_support a ha hu hg hM
  change _ ≤ 4 * (_ + _ + (∑ u, retainedLaw a u * ∑ i, n u i) / h)
  linarith

end
end RetainedAccounting
end PaperMath
