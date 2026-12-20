module

public import PaperMath.Common.GeometricBasicBounds
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

namespace PaperMath

open scoped Classical

noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι]

def coordinateEvaluation (W : Submodule K (ι → K)) (i : ι) : Module.Dual K W :=
  (LinearMap.proj i).comp W.subtype

/-- Coordinate evaluations distinguish every nonzero vector, hence span the dual. -/
theorem coordinateEvaluation_span (W : Submodule K (ι → K)) :
    Submodule.span K (Set.range (coordinateEvaluation W)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro w hw
  have hex : ∃ i, (w : ι → K) i ≠ 0 := by
    by_contra! h
    apply hw
    apply Subtype.ext
    exact funext h
  obtain ⟨i, hi⟩ := hex
  exact ⟨coordinateEvaluation W i, ⟨i, rfl⟩, hi⟩

/-- Every finite-dimensional coordinate subspace has a set of information
coordinates: restriction to them is a linear equivalence. No rank or
information-coordinate hypothesis is assumed. -/
theorem exists_informationCoordinates (W : Submodule K (ι → K)) :
    ∃ a : Fin (Module.finrank K W) ↪ ι,
      ∃ e : W ≃ₗ[K] (Fin (Module.finrank K W) → K),
        ∀ (w : W) i, e w i = (w : ι → K) (a i) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K (coordinateEvaluation W)
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Module.Dual K W) := Module.Basis.mk hli (by
    rw [hspan, coordinateEvaluation_span])
  have hcard : Fintype.card κ = Module.finrank K W := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
  let ec : κ ≃ Fin (Module.finrank K W) := Fintype.equivOfCardEq (by simpa using hcard)
  let b' := b.reindex ec
  let e := (Module.evalEquiv K W).trans b'.dualBasis.equivFun
  refine ⟨⟨fun i => a (ec.symm i), ha.comp ec.symm.injective⟩, e, ?_⟩
  intro w i
  simp [e, b', b, coordinateEvaluation, Module.Basis.dualBasis_equivFun]

variable {κ : Type*} [Fintype κ]

/-- When the second vector vanishes outside the selected coordinates, its dot
product is precisely the dot product of the restrictions. -/
theorem dotProduct_restrict_of_zero_off (a : κ ↪ ι) (u v : ι → K)
    (hv : ∀ i, i ∉ Set.range a → v i = 0) :
    dotProduct u v = dotProduct (u ∘ a) (v ∘ a) := by
  classical
  unfold dotProduct
  calc
    (∑ i, u i * v i) = ∑ i ∈ Finset.univ.image a, u i * v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hnot : i ∉ Set.range a := by simpa using hi
      rw [hv i hnot, mul_zero]
    _ = ∑ k, u (a k) * v (a k) := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => a.injective h

/-- Extend a small certificate by unit weights off its information coordinates. -/
def liftCertificateWeights (a : κ ↪ ι) (b : κ → ℝ) : ι → ℝ :=
  Function.extend a b (fun _ => 1)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem liftCertificateWeights_apply (a : κ ↪ ι) (b : κ → ℝ) (k : κ) :
    liftCertificateWeights a b (a k) = b k := a.injective.extend_apply _ _ _

omit [Fintype ι] [Fintype κ] in
theorem liftCertificateWeights_off (a : κ ↪ ι) (b : κ → ℝ) {i : ι}
    (hi : i ∉ Set.range a) : liftCertificateWeights a b i = 1 :=
  Function.extend_apply' _ _ _ hi

omit [Fintype ι] in
theorem liftCertificateWeights_nonneg (a : κ ↪ ι) (b : κ → ℝ)
    (hb : ∀ k, 0 ≤ b k) : ∀ i, 0 ≤ liftCertificateWeights a b i := by
  intro i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨k, rfl⟩ := hi
    simpa using hb k
  · rw [liftCertificateWeights_off a b hi]
    norm_num

theorem liftCertificateWeights_mass (a : κ ↪ ι) (b : κ → ℝ) :
    certificateMass (liftCertificateWeights a b) =
      (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) + certificateMass b := by
  classical
  let S : Finset ι := Finset.univ.image a
  have hS : S.card = Fintype.card κ := by simp [S, Finset.card_image_of_injective, a.injective]
  have hin : (∑ i ∈ S, liftCertificateWeights a b i) = certificateMass b := by
    rw [show S = Finset.univ.image a from rfl, Finset.sum_image]
    · simp [certificateMass]
    · exact fun _ _ _ _ h => a.injective h
  have hout : (∑ i ∈ Sᶜ, liftCertificateWeights a b i) = (Sᶜ.card : ℝ) := by
    calc
      _ = ∑ _i ∈ Sᶜ, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply liftCertificateWeights_off
        simpa [S] using hi
      _ = _ := by simp
  have hpart := Finset.sum_add_sum_compl S (liftCertificateWeights a b)
  have hcardle : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective a a.injective
  rw [hin, hout, Finset.card_compl, hS, Nat.cast_sub hcardle] at hpart
  unfold certificateMass at hpart ⊢
  linarith

/-- Pull a teaching subspace back through the information-coordinate equivalence,
then include it in the original ambient cube. -/
def coordinateLift {W : Submodule K (ι → K)} (e : W ≃ₗ[K] (κ → K))
    (S : Submodule K (κ → K)) : Submodule K (ι → K) :=
  S.map (W.subtype.comp e.symm.toLinearMap)

omit [Fintype ι] [Fintype κ] in
theorem coordinateLift_le {W : Submodule K (ι → K)} (e : W ≃ₗ[K] (κ → K))
    (S : Submodule K (κ → K)) : coordinateLift e S ≤ W := by
  rintro x ⟨s, hs, rfl⟩
  exact (e.symm s).property

omit [Fintype ι] [Fintype κ] in
theorem coordinateLift_finrank {W : Submodule K (ι → K)} (e : W ≃ₗ[K] (κ → K))
    (S : Submodule K (κ → K)) :
    Module.finrank K (coordinateLift e S) = Module.finrank K S := by
  exact (Submodule.equivMapOfInjective (W.subtype.comp e.symm.toLinearMap)
    (W.injective_subtype.comp e.symm.injective) S).finrank_eq.symm

theorem restrict_orthogonal_coordinateLift {W : Submodule K (ι → K)}
    (a : κ ↪ ι) (e : W ≃ₗ[K] (κ → K))
    (he : ∀ (w : W) k, e w k = (w : ι → K) (a k))
    (S : Submodule K (κ → K)) (y : ι → K)
    (hy : y ∈ orthogonal (coordinateLift e S))
    (hyoff : ∀ i, i ∉ Set.range a → y i = 0) :
    y ∘ a ∈ orthogonal S := by
  intro u hu
  have hf : ((e.symm u : W) : ι → K) ∈ coordinateLift e S := ⟨u, hu, rfl⟩
  have hz := hy _ hf
  have hrow : (((e.symm u : W) : ι → K) ∘ a) = u := by
    funext k
    simpa using (he (e.symm u) k).symm
  change dotProduct (((e.symm u : W) : ι → K)) y = 0 at hz
  rw [dotProduct_restrict_of_zero_off a _ _ hyoff, hrow] at hz
  exact hz

theorem coordinateLift_certificate {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    (S : Submodule (ZMod 2) (κ → ZMod 2)) (b : κ → ℝ)
    (hb : IsCertificate 0 (orthogonal S : Set (κ → ZMod 2)) b) :
    IsCertificate 0 (orthogonal (coordinateLift e S) : Set (ι → ZMod 2))
      (liftCertificateWeights a b) := by
  have hnonneg := liftCertificateWeights_nonneg a b hb.1
  refine ⟨hnonneg, ?_⟩
  intro y hy hne
  by_cases hex : ∃ i, i ∉ Set.range a ∧ y i ≠ 0
  · obtain ⟨i, hi, hyi⟩ := hex
    have hmem : i ∈ differingCoordinates 0 y := by
      simp [differingCoordinates, Ne.symm hyi]
    have hsum := Finset.single_le_sum (fun j _ => hnonneg j) hmem
    simpa only [liftCertificateWeights_off a b hi] using hsum
  · have hyoff : ∀ i, i ∉ Set.range a → y i = 0 := by
      intro i hi
      by_contra h
      exact hex ⟨i, hi, h⟩
    have hya := restrict_orthogonal_coordinateLift a e he S y hy hyoff
    have hne' : y ∘ a ≠ 0 := by
      intro hzero
      apply hne
      funext i
      by_cases hi : i ∈ Set.range a
      · obtain ⟨k, rfl⟩ := hi
        exact congrFun hzero k
      · exact hyoff i hi
    have hsmall := hb.2 (y ∘ a) hya hne'
    have hdiff : differingCoordinates 0 y = (differingCoordinates 0 (y ∘ a)).image a := by
      ext i
      constructor
      · intro hi
        have hyi : y i ≠ 0 := by simpa [differingCoordinates, ne_comm] using hi
        have hirange : i ∈ Set.range a := by
          by_contra h
          exact hyi (hyoff i h)
        obtain ⟨k, rfl⟩ := hirange
        exact Finset.mem_image.mpr ⟨k, by simpa [differingCoordinates] using hi, rfl⟩
      · rintro hi
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        simpa [differingCoordinates] using hk
    rw [hdiff, Finset.sum_image]
    · simpa using hsmall
    · exact fun _ _ _ _ h => a.injective h

/-- Equation (A.12): the actual attained certificate optimum obeys the lifting bound. -/
theorem coordinateLift_tau_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    (S : Submodule (ZMod 2) (κ → ZMod 2)) :
    tau 0 (orthogonal (coordinateLift e S) : Set (ι → ZMod 2)) ≤
      (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) +
        tau 0 (orthogonal S : Set (κ → ZMod 2)) := by
  have h := tau_le_certificate (coordinateLift_certificate a e he S
    (optimalCertificate 0 (orthogonal S : Set (κ → ZMod 2)))
    (optimalCertificate_spec 0 (orthogonal S : Set (κ → ZMod 2))).1)
  rw [liftCertificateWeights_mass] at h
  exact h

theorem coordinateLift_objective_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    (S : Submodule (ZMod 2) (κ → ZMod 2)) :
    linearObjective (coordinateLift e S) ≤
      (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) + linearObjective S := by
  have h := coordinateLift_tau_le a e he S
  simp only [linearObjective, coordinateLift_finrank]
  linarith

/-- Equation (A.10), the complete lifting inequality of Lemma A.4. The
square-root corollary (A.11) additionally requires the separate coding bound. -/
theorem appendix_A4_lifting (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricG W ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
      geometricG (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2)) := by
  obtain ⟨a, e, he⟩ := exists_informationCoordinates W
  let S := optimalSubspace
    (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2))
  have hG := geometricG_le (coordinateLift_le e S)
  have hL := coordinateLift_objective_le a e he S
  exact hG.trans (by simpa [S, geometricG] using hL)

theorem geometricG_zero_coordinates :
    geometricG (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) = 0 := by
  apply le_antisymm
  · simpa using geometricG_le_card (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2))
  · unfold geometricG linearObjective
    exact add_nonneg (Nat.cast_nonneg _) (tau_nonneg _ _)

end
end PaperMath
