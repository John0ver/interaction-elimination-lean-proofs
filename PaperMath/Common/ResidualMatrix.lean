module

public import PaperMath.Common.ResidualChain
public import PaperMath.Common.ExactCertificate

/-! K.1. The same half-eliminating checks and the exact boosted rational witness. -/
@[expose] public section
namespace PaperMath.ResidualChecks
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

def liftRational (q : ι → ℚ) (D : ℕ) (i : ι) : ℚ :=
  min 1 (q i + 1/((D:ℚ)+1))

omit [Fintype ι] in
theorem cast_lift (q : ι → ℚ) (D : ℕ) :
    (fun i => (liftRational q D i : ℝ)) = boostedCertificate (fun i => (q i:ℝ)) D := by
  funext i
  simp [liftRational,boostedCertificate,capWeights,min_comm]

theorem matrix_K6 (W : Submodule (ZMod 2) (ι → ZMod 2)) (D ell : ℕ)
    (he : Fintype.card ι + 1 ≤ 2 ^ ell) :
    ∃ b : ℕ, ∃ H : Matrix (Fin b) ι (ZMod 2),
      Halves W (shortResidualWords W D) H.row ∧ LinearIndependent (ZMod 2) H.row ∧
      rowSpace H ≤ W ∧ H.rank = b ∧ b ≤ min (Module.finrank (ZMod 2) W) (D*ell) ∧
      ∀ y ∈ LinearMap.ker H.mulVecLin, y ∉ orthogonal W → D+1 ≤ (binarySupport y).card := by
  have hs := shortResidualWords_card_lt_pow W D ell he
  obtain ⟨b,H,hh,hi,hw,hr,hb,hlog,hker⟩ :=
    halves_matrix (S := shortResidualWords W D) (W := W)
      (fun y hy => (Finset.mem_filter.mp hy).2.1)
  refine ⟨b,H,hh,hi,hw,hr,le_min hb (hlog.trans (Nat.clog_le_of_le_pow hs)),?_⟩
  intro y hy hn
  have hy' : y ≠ 0 := by rintro rfl; exact hn (orthogonal W).zero_mem
  have hpos : 0 < (binarySupport y).card := by
    by_contra! hzero
    apply hy'
    apply binarySupport_injective
    rw [Finset.card_eq_zero.mp (by omega : (binarySupport y).card = 0)]
    simp [binarySupport]
  by_contra! hw
  exact hker y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hpos,by omega⟩) hy

/-- Equations (K.6)–(K.9) use a single matrix and the exact rational
optimizer of the original residual problem, including all translated roots. -/
theorem matrix_K8 (W : Submodule (ZMod 2) (ι → ZMod 2)) (hr : 1 ≤ Fintype.card ι) :
    let r := Fintype.card ι
    let D := ResidualParameters.cutoff r
    let ell := ResidualParameters.ell r
    let K := (orthogonal W : Set (ι → ZMod 2))
    let M := tau 0 K
    ∃ b : ℕ, ∃ H : Matrix (Fin b) ι (ZMod 2), ∃ q : ι → ℚ,
      let v := fun i => (liftRational q D i : ℝ)
      Halves W (shortResidualWords W D) H.row ∧ LinearIndependent (ZMod 2) H.row ∧
      rowSpace H ≤ W ∧ H.rank = b ∧ b ≤ min (Module.finrank (ZMod 2) W) (D*ell) ∧
      (fun i => (q i:ℝ)) ∈ cappedCertificateSet 0 K ∧ certificateMass (fun i => (q i:ℝ)) = M ∧
      v ∈ cappedCertificateSet 0 (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) ∧
      (∀ z : ι → ZMod 2, IsCertificate z
        ((fun y => y + z) '' (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2))) v) ∧
      (b:ℝ) + certificateMass v ≤ M + D * (ell:ℝ) + r / ((D:ℝ)+1) ∧
      M + D * (ell:ℝ) + r / ((D:ℝ)+1) < M + 2 * Real.sqrt (r * (ell:ℝ)) ∧
      M + 2 * Real.sqrt (r * (ell:ℝ)) ≤ M + 2 * Real.sqrt 2 * residualScale r ∧
      M + 2 * Real.sqrt 2 * residualScale r < M + 3 * residualScale r := by
  intro r D ell K M
  obtain ⟨b,H,hh,hi,hw,he,hb,hker⟩ := matrix_K6 W D ell (Nat.le_pow_clog (by decide) _)
  obtain ⟨q,hq,hm,_⟩ := RationalVertex.exact_optimum 0 K
  have hv := boostedCertificate_feasible (C := (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)))
    hq.1 D hker
  refine ⟨b,H,q,hh,hi,hw,he,hb,hq,hm,?_,?_,?_,?_,?_,?_⟩
  · rw [cast_lift]
    exact ⟨hv,capWeights_le_one _⟩
  · intro z
    rw [cast_lift]
    simpa only [zero_add] using (certificate_translate_iff (0 : ι → ZMod 2) z _ _).mpr hv
  · rw [cast_lift]
    have hd : (b:ℝ) ≤ D * (ell:ℝ) := by exact_mod_cast (le_min_iff.mp hb).2
    have hv' := boostedCertificate_mass_le (a := fun i => (q i:ℝ)) D
    rw [hm] at hv'
    unfold M r
    linarith only [hd,hv']
  · rw [add_assoc]
    exact add_lt_add_right (ResidualParameters.cost_lt_two_sqrt hr) _
  · exact add_le_add_right (ResidualParameters.sqrt_scale_comparison hr).1 _
  · exact add_lt_add_right (ResidualParameters.sqrt_scale_comparison hr).2 _

end
end PaperMath.ResidualChecks
