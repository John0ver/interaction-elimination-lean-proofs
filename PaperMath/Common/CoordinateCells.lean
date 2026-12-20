module

public import PaperMath.Common.CubeGeometry
public import PaperMath.Common.CoordinateLifting
public import PaperMath.Common.CoordinateRelabeling

@[expose] public section

namespace PaperMath

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
noncomputable section
open scoped Classical

local instance coordinateCellsDecidableEqSum : DecidableEq (ι ⊕ κ) := Classical.decEq _

/-- A cell with unrestricted missing coordinates: D × the full κ-cube. -/
def coordinateCylinder (D : Set (ι → ZMod 2)) : Set ((ι ⊕ κ) → ZMod 2) :=
  {x | x ∘ Sum.inl ∈ D}

theorem certificateMass_sum (a : (ι ⊕ κ) → ℝ) :
    certificateMass a = certificateMass (a ∘ Sum.inl) + certificateMass (a ∘ Sum.inr) := by
  simp [certificateMass, Fintype.sum_sum_type]

theorem differing_mass_sum (x y : (ι ⊕ κ) → ZMod 2) (a : (ι ⊕ κ) → ℝ) :
    (∑ i ∈ differingCoordinates x y, a i) =
      (∑ i ∈ differingCoordinates (x ∘ Sum.inl) (y ∘ Sum.inl), a (Sum.inl i)) +
      (∑ j ∈ differingCoordinates (x ∘ Sum.inr) (y ∘ Sum.inr), a (Sum.inr j)) := by
  simp [differingCoordinates, Finset.sum_filter, Fintype.sum_sum_type]

theorem cylinder_certificate_restrict {D : Set (ι → ZMod 2)}
    {z : (ι ⊕ κ) → ZMod 2} {a : (ι ⊕ κ) → ℝ}
    (ha : IsCertificate z (coordinateCylinder D) a) :
    IsCertificate (z ∘ Sum.inl) D (a ∘ Sum.inl) := by
  refine ⟨fun i => ha.1 (Sum.inl i), ?_⟩
  intro y hy hne
  let y' : (ι ⊕ κ) → ZMod 2 := Sum.elim y (z ∘ Sum.inr)
  have hy' : y' ∈ coordinateCylinder D := hy
  have hne' : y' ≠ z := by
    intro h
    apply hne
    funext i
    exact congrFun h (Sum.inl i)
  have h := ha.2 y' hy' hne'
  rw [differing_mass_sum] at h
  have hyI : y' ∘ Sum.inl = y := rfl
  have hyJ : y' ∘ Sum.inr = z ∘ Sum.inr := rfl
  rw [hyI, hyJ] at h
  have hsame : differingCoordinates (z ∘ Sum.inr) (z ∘ Sum.inr) = ∅ := by
    simp [differingCoordinates]
  rw [hsame, Finset.sum_empty, add_zero] at h
  exact h

theorem cylinder_missing_weight_ge_one {D : Set (ι → ZMod 2)}
    {z : (ι ⊕ κ) → ZMod 2} {a : (ι ⊕ κ) → ℝ}
    (hz : z ∈ coordinateCylinder D) (ha : IsCertificate z (coordinateCylinder D) a)
    (j : κ) : 1 ≤ a (Sum.inr j) := by
  let y : (ι ⊕ κ) → ZMod 2 := z + Pi.single (Sum.inr j) 1
  have hy : y ∈ coordinateCylinder D := by
    change y ∘ Sum.inl ∈ D
    have heq : y ∘ Sum.inl = z ∘ Sum.inl := by
      ext i
      simp [y]
    rw [heq]
    exact hz
  have hne : y ≠ z := by
    intro h
    have h' := congrFun h (Sum.inr j)
    simp [y] at h'
  have hdiff : differingCoordinates z y = {Sum.inr j} := by
    ext k
    by_cases hk : k = Sum.inr j
    · subst k
      simp [differingCoordinates, y]
    · simp [differingCoordinates, y, Pi.single_apply, hk]
  have h := ha.2 y hy hne
  simpa [hdiff] using h

theorem cylinder_certificate_of_restrict {D : Set (ι → ZMod 2)}
    {z : (ι ⊕ κ) → ZMod 2} {a : (ι ⊕ κ) → ℝ}
    (hI : IsCertificate (z ∘ Sum.inl) D (a ∘ Sum.inl))
    (hJ : ∀ j, 1 ≤ a (Sum.inr j)) : IsCertificate z (coordinateCylinder D) a := by
  have hnonneg : ∀ k, 0 ≤ a k := by
    intro k
    cases k with
    | inl i => exact hI.1 i
    | inr j => exact le_trans zero_le_one (hJ j)
  refine ⟨hnonneg, ?_⟩
  intro y hy hne
  rw [differing_mass_sum]
  by_cases hIeq : y ∘ Sum.inl = z ∘ Sum.inl
  · have hex : ∃ j, z (Sum.inr j) ≠ y (Sum.inr j) := by
      by_contra! h
      apply hne
      funext k
      cases k with
      | inl i => exact congrFun hIeq i
      | inr j => exact (h j).symm
    obtain ⟨j, hj⟩ := hex
    have hmem : j ∈ differingCoordinates (z ∘ Sum.inr) (y ∘ Sum.inr) := by
      simp [differingCoordinates, hj]
    have hsum := Finset.single_le_sum (fun j _ => hnonneg (Sum.inr j)) hmem
    have hleft := Finset.sum_nonneg (s := differingCoordinates (z ∘ Sum.inl) (y ∘ Sum.inl))
      (fun i _ => hnonneg (Sum.inl i))
    linarith [hJ j]
  · have h := hI.2 (y ∘ Sum.inl) hy hIeq
    have hright := Finset.sum_nonneg (s := differingCoordinates (z ∘ Sum.inr) (y ∘ Sum.inr))
      (fun j _ => hnonneg (Sum.inr j))
    exact le_add_of_le_of_nonneg h hright

/-- The exact product-cell certificate characterization used by Proposition 4.2. -/
theorem cylinder_certificate_iff {D : Set (ι → ZMod 2)}
    {z : (ι ⊕ κ) → ZMod 2} (hz : z ∈ coordinateCylinder D) (a : (ι ⊕ κ) → ℝ) :
    IsCertificate z (coordinateCylinder D) a ↔
      IsCertificate (z ∘ Sum.inl) D (a ∘ Sum.inl) ∧ ∀ j, 1 ≤ a (Sum.inr j) :=
  ⟨fun ha => ⟨cylinder_certificate_restrict ha, cylinder_missing_weight_ge_one hz ha⟩,
    fun h => cylinder_certificate_of_restrict h.1 h.2⟩

/-- Missing coordinates contribute exactly one each to the root certificate. -/
theorem tau_coordinateCylinder {D : Set (ι → ZMod 2)}
    {z : (ι ⊕ κ) → ZMod 2} (hz : z ∈ coordinateCylinder D) :
    tau z (coordinateCylinder D) = (Fintype.card κ : ℝ) + tau (z ∘ Sum.inl) D := by
  apply le_antisymm
  · let a : (ι ⊕ κ) → ℝ := Sum.elim (optimalCertificate (z ∘ Sum.inl) D) (fun _ => 1)
    have ha : IsCertificate z (coordinateCylinder D) a :=
      cylinder_certificate_of_restrict (optimalCertificate_spec (z ∘ Sum.inl) D).1
        (fun _ => le_refl 1)
    have h := tau_le_certificate ha
    rw [certificateMass_sum] at h
    simpa [a, certificateMass, Function.comp_def, tau, add_comm] using h
  · let a := optimalCertificate z (coordinateCylinder D)
    have ha := (optimalCertificate_spec z (coordinateCylinder D)).1
    have hI := tau_le_certificate (cylinder_certificate_restrict ha)
    have hJ : (Fintype.card κ : ℝ) ≤ certificateMass (a ∘ Sum.inr) := by
      calc
        _ = ∑ _j : κ, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j _ => cylinder_missing_weight_ge_one hz ha j)
    change _ ≤ certificateMass a
    rw [certificateMass_sum]
    linarith

def coordinateCylinderEquiv (D : Set (ι → ZMod 2)) :
    coordinateCylinder (κ := κ) D ≃ D × (κ → ZMod 2) where
  toFun x := (⟨x.val ∘ Sum.inl, x.property⟩, x.val ∘ Sum.inr)
  invFun uv := ⟨Sum.elim uv.1.val uv.2, uv.1.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv uv := by rfl

omit [Fintype ι] [Fintype κ] in
theorem coordinateCylinder_nonempty {D : Set (ι → ZMod 2)} (hD : D.Nonempty) :
    (coordinateCylinder (κ := κ) D).Nonempty := by
  obtain ⟨x, hx⟩ := hD
  exact ⟨Sum.elim x 0, hx⟩

theorem card_coordinateCylinder (D : Set (ι → ZMod 2)) :
    (coordinateCylinder (κ := κ) D).toFinset.card =
      D.toFinset.card * Fintype.card (κ → ZMod 2) := by
  simpa only [Set.toFinset_card, Fintype.card_prod] using
    Fintype.card_congr (coordinateCylinderEquiv (κ := κ) D)

theorem sum_coordinateCylinder (D : Set (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) :
    (∑ z ∈ (coordinateCylinder (κ := κ) D).toFinset, f (z ∘ Sum.inl)) =
      (Fintype.card (κ → ZMod 2) : ℝ) * ∑ u ∈ D.toFinset, f u := by
  rw [← Finset.sum_set_coe]
  calc
    (∑ z : coordinateCylinder (κ := κ) D, f (z.val ∘ Sum.inl)) =
        ∑ uv : D × (κ → ZMod 2), f uv.1.val :=
      (coordinateCylinderEquiv (κ := κ) D).sum_comp (fun uv => f uv.1.val)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [← Finset.sum_set_coe, Finset.mul_sum, mul_comm]

theorem cellDeficit_coordinateCylinder {D : Set (ι → ZMod 2)} (hD : D.Nonempty) :
    cellDeficit (coordinateCylinder (κ := κ) D) = cellDeficit D := by
  have hDc : (D.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hD).card_pos.ne'
  have hJc : (Fintype.card (κ → ZMod 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (κ → ZMod 2) ≠ 0)
  rw [cellDeficit, card_coordinateCylinder, Nat.cast_mul, Real.logb_mul hDc hJc,
    logb_card_binaryWords]
  simp only [Fintype.card_sum, Nat.cast_add, cellDeficit]
  ring

theorem meanCertificate_coordinateCylinder {D : Set (ι → ZMod 2)} (hD : D.Nonempty) :
    meanCertificate (coordinateCylinder (κ := κ) D) =
      (Fintype.card κ : ℝ) + meanCertificate D := by
  have hDc : (D.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hD).card_pos.ne'
  have hJc : (Fintype.card (κ → ZMod 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (κ → ZMod 2) ≠ 0)
  have hsum : (∑ z ∈ (coordinateCylinder (κ := κ) D).toFinset,
      tau z (coordinateCylinder D)) =
      ((coordinateCylinder (κ := κ) D).toFinset.card : ℝ) * (Fintype.card κ : ℝ) +
        (Fintype.card (κ → ZMod 2) : ℝ) * ∑ u ∈ D.toFinset, tau u D := by
    rw [Finset.sum_congr rfl (fun z hz => tau_coordinateCylinder (Set.mem_toFinset.mp hz)),
      Finset.sum_add_distrib, sum_coordinateCylinder D (fun u => tau u D)]
    simp
  unfold meanCertificate
  rw [hsum, card_coordinateCylinder, Nat.cast_mul]
  field_simp

theorem cellObjective_coordinateCylinder {D : Set (ι → ZMod 2)} (hD : D.Nonempty) :
    cellObjective (coordinateCylinder (κ := κ) D) =
      (Fintype.card κ : ℝ) + cellObjective D := by
  rw [cellObjective, cellDeficit_coordinateCylinder hD, meanCertificate_coordinateCylinder hD,
    cellObjective]
  ring

/-- The subspace spanned by the known coordinate forms. -/
def knownCoordinateSpace : Submodule (ZMod 2) ((ι ⊕ κ) → ZMod 2) where
  carrier := {v | ∀ j, v (Sum.inr j) = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j; simp [Pi.add_apply, hx j, hy j]
  smul_mem' := by intro a x hx j; simp [Pi.smul_apply, hx j]

theorem mem_orthogonal_knownCoordinateSpace (x : (ι ⊕ κ) → ZMod 2) :
    x ∈ orthogonal (knownCoordinateSpace (ι := ι) (κ := κ)) ↔
      ∀ i, x (Sum.inl i) = 0 := by
  constructor
  · intro hx i
    have hi : Pi.single (Sum.inl i) 1 ∈ knownCoordinateSpace (ι := ι) (κ := κ) := by
      intro j
      simp
    have h := hx _ hi
    change dotProduct (Pi.single (Sum.inl i) 1) x = 0 at h
    simpa using h
  · intro hx v hv
    change dotProduct v x = 0
    simp [dotProduct, Fintype.sum_sum_type, hx, show ∀ j, v (Sum.inr j) = 0 from hv]

theorem coordinateCylinder_saturated (D : Set (ι → ZMod 2)) :
    Saturated (coordinateCylinder (κ := κ) D)
      (orthogonal (knownCoordinateSpace (ι := ι) (κ := κ))) := by
  intro x hx v hv
  have hvl := (mem_orthogonal_knownCoordinateSpace v).mp hv
  have heq : (x + v) ∘ Sum.inl = x ∘ Sum.inl := by
    ext i
    simp [hvl]
  change (x + v) ∘ Sum.inl ∈ D
  rw [heq]
  exact hx

theorem saturated_coordinateCylinder {C : Set ((ι ⊕ κ) → ZMod 2)}
    (hC : Saturated C (orthogonal (knownCoordinateSpace (ι := ι) (κ := κ)))) :
    C = coordinateCylinder ((fun x => x ∘ Sum.inl) '' C) := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hleft⟩
    have hv : x - y ∈ orthogonal (knownCoordinateSpace (ι := ι) (κ := κ)) := by
      rw [mem_orthogonal_knownCoordinateSpace]
      intro i
      change x (Sum.inl i) - y (Sum.inl i) = 0
      rw [show y (Sum.inl i) = x (Sum.inl i) from congrFun hleft i, sub_self]
    have h := hC y hy (x - y) hv
    simpa using h

omit [Fintype κ] in
theorem admissible_top_of_nonempty {D : Set (ι → ZMod 2)} (hD : D.Nonempty) :
    AdmissibleCell ⊤ D := by
  refine ⟨hD, ?_⟩
  have horth : orthogonal (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊥ := by
    rw [← orthogonal_bot, orthogonal_orthogonal]
  rw [horth]
  intro x hx v hv
  have hv0 : v = 0 := hv
  simpa [hv0] using hx

omit [Fintype κ] in
theorem geometricF_top_le (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) ≤ geometricF W :=
  geometricF_le (admissible_top_of_nonempty (optimalCell_spec W).1.1)

/-- Proposition 4.2's exact minimization on a coordinate direct sum. -/
theorem geometricF_knownCoordinateSpace :
    geometricF (knownCoordinateSpace (ι := ι) (κ := κ)) =
      (Fintype.card κ : ℝ) + geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  apply le_antisymm
  · let D := optimalCell (⊤ : Submodule (ZMod 2) (ι → ZMod 2))
    have hD : D.Nonempty := (optimalCell_spec _).1.1
    have h := geometricF_le (W := knownCoordinateSpace (ι := ι) (κ := κ))
      ⟨coordinateCylinder_nonempty hD, coordinateCylinder_saturated D⟩
    rw [cellObjective_coordinateCylinder hD] at h
    exact h
  · let C := optimalCell (knownCoordinateSpace (ι := ι) (κ := κ))
    let D := (fun x : (ι ⊕ κ) → ZMod 2 => x ∘ Sum.inl) '' C
    have hC : AdmissibleCell (knownCoordinateSpace (ι := ι) (κ := κ)) C :=
      (optimalCell_spec _).1
    have hD : D.Nonempty := hC.1.image _
    have heq : C = coordinateCylinder D := saturated_coordinateCylinder hC.2
    have h := geometricF_le (admissible_top_of_nonempty hD)
    have hobj : cellObjective C = (Fintype.card κ : ℝ) + cellObjective D := by
      rw [heq, cellObjective_coordinateCylinder hD]
    change _ ≤ cellObjective C
    linarith

def knownCoordinateSpaceEquiv :
    knownCoordinateSpace (ι := ι) (κ := κ) ≃ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x := x.val ∘ Sum.inl
  invFun x := ⟨Sum.elim x 0, fun _ => rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext k
    cases k with
    | inl i => rfl
    | inr j => exact (x.property j).symm
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
theorem finrank_knownCoordinateSpace :
    Module.finrank (ZMod 2) (knownCoordinateSpace (ι := ι) (κ := κ)) = Fintype.card ι := by
  simpa using (knownCoordinateSpaceEquiv (ι := ι) (κ := κ)).finrank_eq

omit [Fintype κ] in
theorem knownCoordinateSpace_eq_span :
    knownCoordinateSpace (ι := ι) (κ := κ) =
      Submodule.span (ZMod 2) (Set.range (fun i : ι => Pi.single (Sum.inl i) (1 : ZMod 2))) := by
  apply le_antisymm
  · intro v hv
    have heq : v = ∑ i : ι, v (Sum.inl i) • Pi.single (Sum.inl i) (1 : ZMod 2) := by
      ext k
      cases k with
      | inl i => simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      | inr j => simp [Finset.sum_apply, Pi.smul_apply, show v (Sum.inr j) = 0 from hv j]
    rw [heq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩ j
    simp

omit [Fintype κ] in
/-- Knowledge of precisely the coordinate forms indexed by `s`. -/
def coordinateSpace (s : Set ι) : Submodule (ZMod 2) (ι → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun i : s => Pi.single i.val (1 : ZMod 2)))

omit [Fintype ι] [Fintype κ] in
theorem coordinateEquiv_single (e : ι ≃ κ) (i : ι) :
    coordinateEquiv (K := ZMod 2) e (Pi.single i 1) = Pi.single (e i) 1 := by
  ext j
  simp only [coordinateEquiv_apply, Pi.single_apply]
  by_cases h : j = e i
  · subst j
    simp
  · have h' : e.symm j ≠ i := by simpa [← e.apply_eq_iff_eq] using h
    simp [h, h']

omit [Fintype κ] in
theorem coordinateSpace_eq_map (s : Set ι) :
    coordinateSpace s =
      (knownCoordinateSpace (ι := s) (κ := (sᶜ : Set ι))).map
        (coordinateEquiv (Equiv.Set.sumCompl s)).toLinearMap := by
  rw [coordinateSpace, knownCoordinateSpace_eq_span, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Pi.single (Sum.inl i) 1, ⟨i, rfl⟩, by simp [coordinateEquiv_single]⟩
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by simp [coordinateEquiv_single]⟩

omit [Fintype κ] in
theorem geometricF_coordinateSpace (s : Set ι) :
    geometricF (coordinateSpace s) =
      ((Fintype.card ι - Fintype.card s : ℕ) : ℝ) +
        geometricF (⊤ : Submodule (ZMod 2) (s → ZMod 2)) := by
  rw [coordinateSpace_eq_map, geometricF_coordinateEquiv, geometricF_knownCoordinateSpace,
    Fintype.card_compl_set]

theorem geometricF_top_equiv (e : ι ≃ κ) :
    geometricF (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) =
      geometricF (⊤ : Submodule (ZMod 2) (κ → ZMod 2)) := by
  have h := geometricF_coordinateEquiv e (⊤ : Submodule (ZMod 2) (ι → ZMod 2))
  rw [Submodule.map_top, LinearEquiv.range] at h
  exact h.symm

omit [Fintype κ] in
theorem proposition_4_2 (s : Set ι) :
    geometricF (coordinateSpace s) =
      ((Fintype.card ι - Fintype.card s : ℕ) : ℝ) +
        geometricF (⊤ : Submodule (ZMod 2) (Fin (Fintype.card s) → ZMod 2)) := by
  calc
    _ = ((Fintype.card ι - Fintype.card s : ℕ) : ℝ) +
        geometricF (⊤ : Submodule (ZMod 2) (s → ZMod 2)) := geometricF_coordinateSpace s
    _ = _ := congrArg (fun t => ((Fintype.card ι - Fintype.card s : ℕ) : ℝ) + t)
      (geometricF_top_equiv (Fintype.equivFin s))

omit [Fintype κ] in
theorem finrank_coordinateSpace (s : Set ι) :
    Module.finrank (ZMod 2) (coordinateSpace s) = Fintype.card s := by
  rw [coordinateSpace_eq_map, LinearEquiv.finrank_map_eq, finrank_knownCoordinateSpace]

omit [Fintype κ] in
theorem geometricF_of_card_zero (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Fintype.card ι = 0) : geometricF W = 0 := by
  apply le_antisymm
  · exact (geometricF_le_geometricG W).trans (le_of_eq (geometricG_of_card_zero W hr))
  · exact geometricF_nonneg W

omit [Fintype κ] in
@[simp] theorem geometricG_bot :
    geometricG (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = (Fintype.card ι : ℝ) := by
  have hV : optimalSubspace (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊥ :=
    le_bot_iff.mp (optimalSubspace_spec _).1
  simp [geometricG, hV, linearObjective, tau_univ]

end
end PaperMath
