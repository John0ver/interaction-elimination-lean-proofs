module

public import PaperMath.Appendix.C1

/-! C.2 (the rounding inequality). Equal-mass fibers of uniform randomness and the law of a sampled trial. -/
@[expose] public section
namespace PaperMath.CandidateVerifier.Exact
noncomputable section
open scoped Classical
open BSC FiniteStopping CandidateTrials FiniteProductLaw CertificateSampling


variable {ι : Type*} [Fintype ι]

/-- Realize all point probabilities simultaneously by partitioning the
uniform Boolean cube, expressed as equality for every real test function. -/
theorem draw (q : ι → ℝ) (b : ℕ) (hs : ∑ i, q i = 1)
    (hd : ∀ i, ∃ n : ℕ, q i = (n:ℝ)/2^b) :
    ∃ select : (Fin b → Bool) → ι, ∀ f : ι → ℝ,
      (∑ w, f (select w))/(2:ℝ)^b = ∑ i, q i * f i := by
  choose n hn using hd
  have hn' : (∑ i, n i) = 2^b := by
    have he : (∑ i, (n i:ℝ))/(2:ℝ)^b = 1 := by
      rw [Finset.sum_div]
      simpa only [hn] using hs
    have h := (div_eq_one_iff_eq (by positivity)).mp he
    exact_mod_cast h
  have hc : Fintype.card (Fin b → Bool) = Fintype.card (Σ i, Fin (n i)) := by
    simp [Fintype.card_sigma,hn']
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun w => (e w).1,fun f => ?_⟩
  rw [e.sum_comp (fun u => f u.1),Fintype.sum_sigma,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hn,div_mul_eq_mul_div]

/-- The fresh coordinate and its conditional observation path have
the mixture law used inside the stopped C.1 verifier. -/
theorem trial_draw (q p : ι → ℝ) (b T : ℕ) (hs : ∑ i, q i = 1)
    (hd : ∀ i, ∃ n : ℕ, q i = (n:ℝ)/2^b) :
    ∃ select : (Fin b → Bool) → ι, ∀ x z (f : Trial ι T → ℝ),
      (∑ w, ∑ u, pathLaw p x z T (select w) u * f (select w,u))/(2:ℝ)^b =
        ∑ y, trialLaw q p x z T y * f y := by
  obtain ⟨select,h⟩ := draw q b hs hd
  refine ⟨select,fun x z f => ?_⟩
  rw [h (fun i => ∑ u, pathLaw p x z T i u * f (i,u)),Fintype.sum_prod_type]
  simp only [trialLaw,mixtureWeight,Finset.mul_sum,mul_assoc]

theorem appendix_C2_rounding {z : ι → ZMod 2} {D : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z D a) (hcap : ∀ i, a i ≤ 1)
    (hne : ∃ y ∈ D, y ≠ z) :
    let b := Nat.clog 2 (2 * Fintype.card ι ^ 2)
    let Q : ℕ := 2 ^ b
    ∃ q : ι → ℝ, (∑ i, q i = 1) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ I : Finset ι, 1 ≤ ∑ i ∈ I, a i →
        1 / (2 * certificateMass a) ≤ 1 / certificateMass a - Fintype.card ι / (Q:ℝ) ∧
        1 / certificateMass a - Fintype.card ι / (Q:ℝ) ≤ ∑ i ∈ I, q i) ∧
      ∃ select : (Fin b → Bool) → ι, ∀ f : ι → ℝ,
        (∑ w, f (select w))/(2:ℝ)^b = ∑ i, q i * f i := by
  intro b Q
  obtain ⟨y,hy,hyz⟩ := hne
  have ht : 0 < certificateMass a := lt_of_lt_of_le zero_lt_one (ha.one_le_mass hy hyz)
  have htr : certificateMass a ≤ (Fintype.card ι:ℝ) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcap i)).trans (by simp)
  have hQ : 2 * Fintype.card ι ^ 2 ≤ Q := Nat.le_pow_clog (by norm_num) _
  have hr : (0:ℝ) < Fintype.card ι := ht.trans_le htr
  have hr' : 0 < Fintype.card ι := by exact_mod_cast hr
  have hQ' : 0 < Q := by dsimp [Q]; positivity
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ'
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hr'
  let p := fun i => a i / certificateMass a
  let q := distribution p Q i₀
  obtain ⟨hp,hs⟩ := normalized_weights ha ht
  have hsum : ∑ i, q i = 1 := distribution_sum p Q i₀ hQ' hp hs
  have hd : ∀ i, ∃ n : ℕ, q i = (n:ℝ)/2^b := by
    intro i
    exact ⟨numerator p Q i₀ i,by simp [q,distribution,Q]⟩
  refine ⟨q,hsum,distribution_nonneg p Q i₀,?_,draw q b hsum hd⟩
  intro I hI
  constructor
  · have hh : (Fintype.card ι:ℝ)/Q ≤ 1/(2*certificateMass a) := by
      rw [div_le_div_iff₀ hQr (by positivity)]
      have hu : 2 * (Fintype.card ι:ℝ)^2 ≤ Q := by exact_mod_cast hQ
      nlinarith [mul_le_mul_of_nonneg_left htr hr.le]
    linarith [show 1 / certificateMass a = 2 * (1 / (2 * certificateMass a)) by ring]
  · apply le_trans _ (subset_distribution_lower p Q i₀ hQ' I)
    refine sub_le_sub ?_ le_rfl
    unfold p
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hI ht.le

end
end PaperMath.CandidateVerifier.Exact
