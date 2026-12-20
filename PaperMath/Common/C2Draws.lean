module

public import PaperMath.Common.C2Powers
public import PaperMath.Common.CandidateDecisions

/-! C.2. The same publicly fixed proposal family has a Boolean source and attains both cost and the intermediate risk bound. -/
@[expose] public section
namespace PaperMath.C2
noncomputable section
open scoped Classical
open BSC CandidateVerifier FiniteProductLaw


variable {ι : Type*} [Fintype ι]

abbrev CoinWord (ι : Type*) [Fintype ι] :=
  Fin (Nat.clog 2 (2 * Fintype.card ι ^ 2)) → Bool

def Draws {D : Set (ι → ZMod 2)} {p : ι → ℝ} {H : ℕ}
    (F : VerifierFamily D p H) (s : (ι → ZMod 2) → CoinWord ι → ι) : Prop :=
  ∀ z (f : ι → ℝ), (∑ w, f (s z w)) /
    (2:ℝ)^Nat.clog 2 (2 * Fintype.card ι ^ 2) = ∑ i, F.q z i * f i

/-- A single public family of draws indexed by proposals. The extension
outside D is immaterial because those proposals are rejected immediately. -/
theorem simultaneous (D : Set (ι → ZMod 2)) (hD : ¬ D.Subsingleton)
    (p : ι → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8) (H : ℕ) (hH : 1 ≤ H) :
    ∃ F : VerifierFamily D p H, ∃ s, Draws F s := by
  let b := Nat.clog 2 (2 * Fintype.card ι ^ 2)
  have hex (z : ι → ZMod 2) (hz : z ∈ D) :
      1 ≤ tau z D ∧ ∃ q : ι → ℝ, ∃ s : CoinWord ι → ι,
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ Guarantees q p z D (tau z D) H ∧
      ∀ f : ι → ℝ, (∑ w, f (s w))/(2:ℝ)^b = ∑ i, q i * f i := by
    obtain ⟨ht,_,q,hq,hs,hd,hg⟩ := appendix_C1 hz hD
      (optimalCertificate_spec z D).1 (optimalCertificate_spec z D).2.1 p hp H hH
    obtain ⟨s,hsel⟩ := Exact.draw q b hs hd
    exact ⟨ht,q,s,hq,hs,hg,hsel⟩
  obtain ⟨z₀,hz₀⟩ := (Set.not_subsingleton_iff.mp hD).nonempty
  choose q s hn hs hg he using (fun z : D => (hex z z.property).2)
  let a := fun z => if hz : z ∈ D then (⟨z,hz⟩ : D) else ⟨z₀,hz₀⟩
  let F : VerifierFamily D p H :=
    { q := fun z => q (a z)
      q_nonneg := fun z => hn (a z)
      q_sum := fun z => hs (a z)
      one_le_tau := fun z hz => (hex z hz).1
      guarantees := fun z hz => by simpa [a,hz] using hg ⟨z,hz⟩ }
  exact ⟨F,fun z => s (a z),fun z => he (a z)⟩

/-- The same family attains the stronger intermediate risk σ/2 on
every root, before weakening the risk to σ in the corollary. -/
theorem appendix_C12 {D : Set (ι → ZMod 2)} (hD : ¬ D.Subsingleton)
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hrR : Fintype.card ι ≤ R) {δ t : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R:ℝ)+1) ≤ Real.log (1/δ))
    (ht : ∀ z ∈ D, tau z D ≤ t) :
    let L := Real.log (1/δ)
    let σ := δ / (m:ℝ)
    let J := attemptCount R
    let H := verificationHeight J σ
    let r := (Fintype.card ι:ℝ)
    let n := majoritySamples (r+1)
    let nf := majoritySamples (4*r/σ)
    ∃ F : VerifierFamily D p H, ∃ s, Draws F s ∧ ∀ x ∈ D,
      (∑ u, stageLaw F x n J nf u * if stageOutcome D p H n J nf u = x then 0 else 1)
        ≤ σ/2 ∧
      (∑ u, stageLaw F x n J nf u * (stageCalls D p H n J nf u:ℝ)) ≤
        (2:ℝ)^34 * (t*L + r*Real.log (r+1) + r*L/(R:ℝ)^3) := by
  intro L σ J H r n nf
  have hH : 1 ≤ H := verificationHeight_pos _ _
  obtain ⟨F,s,hsel⟩ := simultaneous D hD p hp H hH
  obtain ⟨z,hz⟩ := (Set.not_subsingleton_iff.mp hD).nonempty
  have ht0 := (F.one_le_tau z hz).trans (ht z hz)
  have hr : 1 ≤ Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have := F.q_sum z
    simp at this
  obtain ⟨hs,hs',_⟩ := confidence_parameters hR hm hd hL
  refine ⟨F,s,hsel,fun x hx => ?_⟩
  have h := stage_bounds F hp hH hr ht0 ht σ hs hs' J x hx
  exact ⟨h.2.2.1.trans (risk_numeric_bound hR hm hd hL).1,
    h.2.2.2.trans (fee_numeric_bound hR hm hmR hr hrR hd hL ht0)⟩

end
end PaperMath.C2
