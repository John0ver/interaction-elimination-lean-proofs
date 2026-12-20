module

public import PaperMath.Common.CoordinateCells

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The normalized observation map associated with information coordinates. -/
def informationObservation {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (e : W ≃ₗ[ZMod 2] (κ → ZMod 2)) : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) where
  toFun x k := dotProduct (e.symm (Pi.single k 1) : ι → ZMod 2) x
  map_add' x y := by ext k; simp [dotProduct_add]
  map_smul' c x := by ext k; simp [dotProduct_smul]

theorem informationObservation_zero_off {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    (x : ι → ZMod 2) (hx : ∀ i, i ∉ Set.range a → x i = 0) :
    informationObservation e x = x ∘ a := by
  ext k
  change dotProduct (e.symm (Pi.single k 1) : ι → ZMod 2) x = x (a k)
  rw [dotProduct_restrict_of_zero_off a _ _ hx]
  have hrow : ((e.symm (Pi.single k 1) : ι → ZMod 2) ∘ a) = Pi.single k 1 := by
    ext j
    simpa using (he (e.symm (Pi.single k 1)) j).symm
  rw [hrow]
  simp

/-- Extension by zero on coordinates outside the information set. -/
def informationSection (a : κ ↪ ι) : (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun u := Function.extend a u 0
  map_add' u v := by
    ext i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      simp only [a.injective.extend_apply, Pi.add_apply]
    · simp [Function.extend_apply' _ _ _ hi]
  map_smul' c u := by
    ext i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      simp only [a.injective.extend_apply, Pi.smul_apply, RingHom.id_apply]
    · simp [Function.extend_apply' _ _ _ hi]

omit [Fintype ι] in
@[simp] theorem informationSection_apply (a : κ ↪ ι) (u : κ → ZMod 2) (k : κ) :
    informationSection a u (a k) = u k := a.injective.extend_apply _ _ _

omit [Fintype ι] in
theorem informationSection_off (a : κ ↪ ι) (u : κ → ZMod 2) {i : ι}
    (hi : i ∉ Set.range a) : informationSection a u i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem informationObservation_section {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k)) (u : κ → ZMod 2) :
    informationObservation e (informationSection a u) = u := by
  rw [informationObservation_zero_off a e he _ (fun _ hi => informationSection_off a u hi)]
  ext k
  exact informationSection_apply a u k

theorem informationObservation_ker {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (e : W ≃ₗ[ZMod 2] (κ → ZMod 2)) :
    LinearMap.ker (informationObservation e) = orthogonal W := by
  ext x
  constructor
  · intro hx w hw
    have hq : ∀ k, dotProduct (e.symm (Pi.single k 1) : ι → ZMod 2) x = 0 :=
      fun k => congrFun hx k
    have heq : (⟨w, hw⟩ : W) = ∑ k, e ⟨w, hw⟩ k • e.symm (Pi.single k 1) := by
      apply e.injective
      simp only [map_sum, map_smul, e.apply_symm_apply]
      ext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hval := congrArg (fun u : W => (u : ι → ZMod 2)) heq
    change dotProduct ((⟨w, hw⟩ : W) : ι → ZMod 2) x = 0
    rw [hval]
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_dotProduct, smul_dotProduct, hq,
      smul_zero, Finset.sum_const_zero]
  · intro hx
    ext k
    exact hx _ (e.symm (Pi.single k 1)).property

def informationCell {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (e : W ≃ₗ[ZMod 2] (κ → ZMod 2)) (D : Set (κ → ZMod 2)) : Set (ι → ZMod 2) :=
  informationObservation e ⁻¹' D

def informationCellEquiv {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k)) (D : Set (κ → ZMod 2)) :
    informationCell e D ≃ D × (orthogonal W : Set (ι → ZMod 2)) where
  toFun x := (⟨informationObservation e x.val, x.property⟩,
    ⟨x.val - informationSection a (informationObservation e x.val), by
      rw [← informationObservation_ker e]
      simp [LinearMap.mem_ker, informationObservation_section a e he]⟩)
  invFun uv := ⟨informationSection a uv.1.val + uv.2.val, by
    have hz : informationObservation e uv.2.val = 0 := by
      ext k
      exact uv.2.property _ (e.symm (Pi.single k 1)).property
    change informationObservation e _ ∈ D
    simpa only [map_add, informationObservation_section a e he, hz, add_zero]
      using uv.1.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv uv := by
    have hz : informationObservation e uv.2.val = 0 := by
      ext k
      exact uv.2.property _ (e.symm (Pi.single k 1)).property
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, informationObservation_section a e he, hz, add_zero]
    · apply Subtype.ext
      simp only [map_add, informationObservation_section a e he, hz, add_zero]
      abel

theorem informationCell_nonempty {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    {D : Set (κ → ZMod 2)} (hD : D.Nonempty) : (informationCell e D).Nonempty := by
  obtain ⟨u, hu⟩ := hD
  exact ⟨informationSection a u, by
    change informationObservation e (informationSection a u) ∈ D
    rwa [informationObservation_section a e he]⟩

theorem informationCell_saturated {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (e : W ≃ₗ[ZMod 2] (κ → ZMod 2)) (D : Set (κ → ZMod 2)) :
    Saturated (informationCell e D) (orthogonal W) := by
  intro x hx v hv
  have hzero : informationObservation e v = 0 := by
    rw [← informationObservation_ker e] at hv
    exact hv
  change informationObservation e (x + v) ∈ D
  change informationObservation e x ∈ D at hx
  simpa only [map_add, hzero, add_zero] using hx

theorem card_informationCell {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k)) (D : Set (κ → ZMod 2)) :
    (informationCell e D).toFinset.card =
      D.toFinset.card * (orthogonal W : Set (ι → ZMod 2)).toFinset.card := by
  simpa only [Set.toFinset_card, Fintype.card_prod, informationObservation_ker e] using
    Fintype.card_congr (informationCellEquiv a e he D)

theorem sum_informationCell {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k)) (D : Set (κ → ZMod 2))
    (f : (κ → ZMod 2) → ℝ) :
    (∑ z ∈ (informationCell e D).toFinset, f (informationObservation e z)) =
      ((orthogonal W : Set (ι → ZMod 2)).toFinset.card : ℝ) * ∑ u ∈ D.toFinset, f u := by
  rw [← Finset.sum_set_coe]
  calc
    (∑ z : informationCell e D, f (informationObservation e z.val)) =
        ∑ uv : D × (orthogonal W : Set (ι → ZMod 2)), f uv.1.val :=
      (informationCellEquiv a e he D).sum_comp (fun uv => f uv.1.val)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [← Finset.sum_set_coe, Finset.mul_sum, mul_comm, Set.toFinset_card]

theorem informationCell_certificate {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    (D : Set (κ → ZMod 2)) (z : ι → ZMod 2) (b : κ → ℝ)
    (hb : IsCertificate (informationObservation e z) D b) :
    IsCertificate z (informationCell e D) (liftCertificateWeights a b) := by
  have hnonneg := liftCertificateWeights_nonneg a b hb.1
  refine ⟨hnonneg, ?_⟩
  intro y hy hne
  by_cases hex : ∃ i, i ∉ Set.range a ∧ z i ≠ y i
  · obtain ⟨i, hi, hyi⟩ := hex
    have hmem : i ∈ differingCoordinates z y := by simp [differingCoordinates, hyi]
    have hsum := Finset.single_le_sum (fun j _ => hnonneg j) hmem
    simpa only [liftCertificateWeights_off a b hi] using hsum
  · have heqoff : ∀ i, i ∉ Set.range a → z i = y i := by
      intro i hi
      by_contra h
      exact hex ⟨i, hi, h⟩
    have hdiff := informationObservation_zero_off a e he (z - y) (by
      intro i hi
      exact sub_eq_zero.mpr (heqoff i hi))
    rw [map_sub] at hdiff
    have hiff (k : κ) :
        informationObservation e z k ≠ informationObservation e y k ↔ z (a k) ≠ y (a k) := by
      have hk := congrFun hdiff k
      change informationObservation e z k - informationObservation e y k = z (a k) - y (a k) at hk
      rw [← sub_ne_zero, hk, sub_ne_zero]
    have hqne : informationObservation e y ≠ informationObservation e z := by
      intro hq
      apply hne
      ext i
      by_cases hi : i ∈ Set.range a
      · obtain ⟨k, rfl⟩ := hi
        have hk := congrFun hdiff k
        rw [hq, sub_self] at hk
        exact (sub_eq_zero.mp hk.symm).symm
      · exact (heqoff i hi).symm
    have hsmall := hb.2 (informationObservation e y) hy hqne
    have hset : differingCoordinates z y =
        (differingCoordinates (informationObservation e z) (informationObservation e y)).image a := by
      ext i
      constructor
      · intro hi
        have hzi : z i ≠ y i := by simpa [differingCoordinates] using hi
        have hirange : i ∈ Set.range a := by
          by_contra h
          exact hzi (heqoff i h)
        obtain ⟨k, rfl⟩ := hirange
        exact Finset.mem_image.mpr ⟨k, by simpa [differingCoordinates] using (hiff k).mpr hzi, rfl⟩
      · intro hi
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        simpa [differingCoordinates] using (hiff k).mp (by simpa [differingCoordinates] using hk)
    rw [hset, Finset.sum_image]
    · simpa using hsmall
    · exact fun _ _ _ _ h => a.injective h

theorem informationCell_tau_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    (D : Set (κ → ZMod 2)) (z : ι → ZMod 2) :
    tau z (informationCell e D) ≤ (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) +
      tau (informationObservation e z) D := by
  have h := tau_le_certificate (informationCell_certificate a e he D z
    (optimalCertificate (informationObservation e z) D)
    (optimalCertificate_spec (informationObservation e z) D).1)
  rw [liftCertificateWeights_mass] at h
  exact h

theorem informationCell_deficit {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    {D : Set (κ → ZMod 2)} (hD : D.Nonempty) :
    cellDeficit (informationCell e D) = cellDeficit D := by
  have hDc : (D.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hD).card_pos.ne'
  have hKc : (((orthogonal W : Set (ι → ZMod 2)).toFinset.card) : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr ⟨0, (orthogonal W).zero_mem⟩).card_pos.ne'
  have hd := cellDeficit_orthogonal W
  have hr : Module.finrank (ZMod 2) W = Fintype.card κ := by simpa using e.finrank_eq
  rw [hr] at hd
  unfold cellDeficit at hd ⊢
  rw [card_informationCell a e he, Nat.cast_mul, Real.logb_mul hDc hKc]
  linarith

theorem informationCell_mean_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    {D : Set (κ → ZMod 2)} (hD : D.Nonempty) :
    meanCertificate (informationCell e D) ≤
      (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) + meanCertificate D := by
  have hDc : (D.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hD).card_pos.ne'
  have hKc : (((orthogonal W : Set (ι → ZMod 2)).toFinset.card) : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr ⟨0, (orthogonal W).zero_mem⟩).card_pos.ne'
  have hs := Finset.sum_le_sum (fun z (_ : z ∈ (informationCell e D).toFinset) =>
    informationCell_tau_le a e he D z)
  rw [Finset.sum_add_distrib, sum_informationCell a e he D (fun u => tau u D)] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hdiv := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (informationCell e D).toFinset.card)
  change meanCertificate (informationCell e D) ≤ _ at hdiv
  refine hdiv.trans_eq ?_
  rw [card_informationCell a e he, Nat.cast_mul]
  unfold meanCertificate
  field_simp

theorem informationCell_objective_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = (w : ι → ZMod 2) (a k))
    {D : Set (κ → ZMod 2)} (hD : D.Nonempty) :
    cellObjective (informationCell e D) ≤
      (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) + cellObjective D := by
  have h := informationCell_mean_le a e he hD
  rw [cellObjective, informationCell_deficit a e he hD, cellObjective]
  linarith

/-- The genuine nonlinear lifting bound of Proposition 4.3. -/
theorem geometricF_le_rank_envelope (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF W ≤ (Fintype.card ι : ℝ) - (Module.finrank (ZMod 2) W : ℝ) +
      geometricF (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2)) := by
  obtain ⟨a, e, he⟩ := exists_informationCoordinates W
  let D := optimalCell (⊤ : Submodule (ZMod 2) (Fin (Module.finrank (ZMod 2) W) → ZMod 2))
  have hD : D.Nonempty := (optimalCell_spec _).1.1
  have hadm : AdmissibleCell W (informationCell e D) :=
    ⟨informationCell_nonempty a e he hD, informationCell_saturated e D⟩
  have h := (geometricF_le hadm).trans (informationCell_objective_le a e he hD)
  simpa only [Fintype.card_fin, D, geometricF] using h

end
end PaperMath
