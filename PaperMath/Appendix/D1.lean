module

public import PaperMath.Common.OffsetCellCode
public import PaperMath.Common.UniformGoodRoots
public import PaperMath.Common.TranslateCoverBits

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Equation (D.1), in the quotient dimension h rather than the ambient dimension r. -/
theorem goodRoot_cover_size_source
    (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (hQ : Function.Surjective Q)
    {C : Set (ι → ZMod 2)} (hC : C.Nonempty) (hs : Saturated C (LinearMap.ker Q)) :
    Nat.ceil ((Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1) *
      (Fintype.card (κ → ZMod 2) : ℝ) / ((Q '' uniformGoodRoots C).toFinset.card : ℝ)) ≤
    Nat.ceil (((Fintype.card κ : ℝ) * Real.log 2 + 1) * (2 : ℝ) ^ (cellDeficit C + 1)) := by
  have hG := uniformGoodRoots_nonempty_of_nonempty hC
  have hGpos : (0 : ℝ) < (uniformGoodRoots C).toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hG).card_pos
  have hCpos : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have hratio := saturated_quotient_ratio Q hQ (uniformGoodRoots_saturated hs) hG
  have hratio_le : (Fintype.card (ι → ZMod 2) : ℝ) /
      ((uniformGoodRoots C).toFinset.card : ℝ) ≤
      2 * (Fintype.card (ι → ZMod 2) : ℝ) / (C.toFinset.card : ℝ) := by
    apply (div_le_div_iff₀ hGpos hCpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left (uniformGoodRoots_half_of_nonempty hC)
      (Nat.cast_nonneg (Fintype.card (ι → ZMod 2)))]
  have hpower : (2 : ℝ) ^ (cellDeficit C + 1) =
      2 * (Fintype.card (ι → ZMod 2) : ℝ) / (C.toFinset.card : ℝ) := by
    rw [cellDeficit, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hCpos]
    simp only [Real.rpow_one, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Nat.ceil_mono
  calc
    _ = (Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1) *
        ((Fintype.card (κ → ZMod 2) : ℝ) / ((Q '' uniformGoodRoots C).toFinset.card : ℝ)) := by ring
    _ = ((Fintype.card κ : ℝ) * Real.log 2 + 1) *
        ((Fintype.card (ι → ZMod 2) : ℝ) / ((uniformGoodRoots C).toFinset.card : ℝ)) := by
      rw [hratio, log_card_binaryWords]
    _ ≤ ((Fintype.card κ : ℝ) * Real.log 2 + 1) *
        (2 * (Fintype.card (ι → ZMod 2) : ℝ) / (C.toFinset.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = _ := by rw [hpower]

omit [Fintype ι] in
/-- The dimension-zero quotient needs just one translate, as specified in D.1. -/
theorem zero_quotient_one_translate (hκ : Fintype.card κ = 0)
    (D : Finset (κ → ZMod 2)) (hD : D.Nonempty) :
    ∃ v : Fin 1 → (κ → ZMod 2), ∀ t, ∃ i : Fin 1, t - v i ∈ D := by
  let : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ
  obtain ⟨u, hu⟩ := hD
  refine ⟨fun _ => 0, fun t => ⟨0, ?_⟩⟩
  exact Subsingleton.elim u (t - 0) ▸ hu

/-- Passing to the quotient and retaining half the roots gives the quantitative
cover size used for the binary-label bound. -/
theorem goodRoot_cover_size_le
    (Q : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (hQ : Function.Surjective Q)
    (hdim : Fintype.card κ ≤ Fintype.card ι)
    {C : Set (ι → ZMod 2)} (hC : C.Nonempty) (hs : Saturated C (LinearMap.ker Q)) :
    Nat.ceil ((Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1) *
      (Fintype.card (κ → ZMod 2) : ℝ) / ((Q '' uniformGoodRoots C).toFinset.card : ℝ)) ≤
    Nat.ceil (((Fintype.card ι : ℝ) * Real.log 2 + 1) * 2 *
      (2 : ℝ) ^ Fintype.card ι / (C.toFinset.card : ℝ)) := by
  have hG := uniformGoodRoots_nonempty_of_nonempty hC
  have hsG := uniformGoodRoots_saturated hs
  have hGpos : (0 : ℝ) < (uniformGoodRoots C).toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hG).card_pos
  have hCpos : (0 : ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hC).card_pos
  have hratio := saturated_quotient_ratio Q hQ hsG hG
  have hratio_le : (Fintype.card (ι → ZMod 2) : ℝ) /
      ((uniformGoodRoots C).toFinset.card : ℝ) ≤
      2 * (Fintype.card (ι → ZMod 2) : ℝ) / (C.toFinset.card : ℝ) := by
    apply (div_le_div_iff₀ hGpos hCpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left (uniformGoodRoots_half_of_nonempty hC)
      (Nat.cast_nonneg (Fintype.card (ι → ZMod 2)))]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1 ≤
      (Fintype.card ι : ℝ) * Real.log 2 + 1 := by
    rw [log_card_binaryWords]
    have hdimR : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by exact_mod_cast hdim
    nlinarith
  apply Nat.ceil_mono
  calc
    _ = (Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1) *
        ((Fintype.card (κ → ZMod 2) : ℝ) / ((Q '' uniformGoodRoots C).toFinset.card : ℝ)) := by ring
    _ = (Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1) *
        ((Fintype.card (ι → ZMod 2) : ℝ) / ((uniformGoodRoots C).toFinset.card : ℝ)) := by rw [hratio]
    _ ≤ ((Fintype.card ι : ℝ) * Real.log 2 + 1) *
        (2 * (Fintype.card (ι → ZMod 2) : ℝ) / (C.toFinset.card : ℝ)) :=
      mul_le_mul hlog hratio_le (by positivity) (by positivity)
    _ = _ := by simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- Lemma D.1 with the universal additive bit constant fixed to 3.
The encoder's sole input is the expert record t; the decoder's only private
inputs are the label and the subsequently learned offset d. No true word is
supplied to either function. The guarantee is for every root of every cell. -/
theorem appendix_D1 (Q : Matrix κ ι (ZMod 2)) (hQ : Q.rank = Fintype.card κ)
    (C : Set (ι → ZMod 2)) (hC : C.Nonempty)
    (hs : Saturated C (orthogonal (rowSpace Q))) :
    ∃ B : ℕ, (B : ℝ) ≤ cellDeficit C + Real.logb 2 ((Fintype.card ι : ℝ) + 1) + 3 ∧
      ∃ encode : (κ → ZMod 2) → (Fin B → ZMod 2),
      ∃ decode : (Fin B → ZMod 2) → (κ → ZMod 2) → Set (ι → ZMod 2),
        (∀ x d, x ∈ decode (encode (Q.mulVec x + d)) d) ∧
        (∀ label d z, z ∈ decode label d → tau z (decode label d) ≤ 2 * meanCertificate C) := by
  have hsurj : Function.Surjective Q.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hQ
  have hdim : Fintype.card κ ≤ Fintype.card ι := by
    rw [← hQ]
    exact Q.rank_le_card_width
  have hs' : Saturated C (LinearMap.ker Q.mulVecLin) := by
    rwa [orthogonal_rowSpace] at hs
  let G := uniformGoodRoots C
  let D := (Q.mulVecLin '' G).toFinset
  let M := Nat.ceil ((Real.log (Fintype.card (κ → ZMod 2) : ℝ) + 1) *
    (Fintype.card (κ → ZMod 2) : ℝ) / (D.card : ℝ))
  have hG : G.Nonempty := uniformGoodRoots_nonempty_of_nonempty hC
  have hD : D.Nonempty := Set.toFinset_nonempty.mpr (hG.image Q.mulVecLin)
  obtain ⟨v, hv⟩ := exists_translate_cover D hD
  have hM : M ≤ Nat.ceil (((Fintype.card ι : ℝ) * Real.log 2 + 1) * 2 *
      (2 : ℝ) ^ Fintype.card ι / (C.toFinset.card : ℝ)) :=
    goodRoot_cover_size_le Q.mulVecLin hsurj hdim hC hs'
  have hc : 1 ≤ C.toFinset.card := (Set.toFinset_nonempty.mpr hC).card_pos
  have hcr : C.toFinset.card ≤ 2 ^ Fintype.card ι := by
    simpa only [Fintype.card_fun, ZMod.card] using Finset.card_le_univ C.toFinset
  obtain ⟨B, ⟨e⟩, hB⟩ := translate_cover_binary_encoding (Fintype.card ι) M C.toFinset.card hc hcr hM
  let index : (κ → ZMod 2) → Fin M := firstCoverIndex D v hv
  let encode := e ∘ index
  refine ⟨B, ?_, encode, offsetDecodedCell Q.mulVecLin encode, ?_, ?_⟩
  · simpa only [cellDeficit] using hB
  · exact fun x d => offsetDecodedCell_contains Q.mulVecLin encode x d
  · intro label d z hz
    let i := index (Q.mulVecLin z + d)
    have hi : e i = label := hz
    have heq : offsetDecodedCell Q.mulVecLin encode label d =
        offsetDecodedCell Q.mulVecLin index i d := by
      rw [← hi]
      exact offsetDecodedCell_embedding Q.mulVecLin index e i d
    rw [heq] at hz ⊢
    exact offsetDecodedCell_certificate Q.mulVecLin hsurj (uniformGoodRoots_saturated hs')
      (fun _ hz => uniformGoodRoots_tau hz) v hv i d z hz

/-- The singleton clause of D.1: saturation makes Q invertible, and a public
length-r encoding of the record permits exact recovery once d is known. -/
theorem appendix_D1_singleton (Q : Matrix κ ι (ZMod 2)) (hQ : Q.rank = Fintype.card κ)
    (z : ι → ZMod 2) (hs : Saturated ({z} : Set (ι → ZMod 2)) (orthogonal (rowSpace Q))) :
    Fintype.card κ = Fintype.card ι ∧
      ∃ encode : (κ → ZMod 2) → (Fin (Fintype.card ι) → ZMod 2),
      ∃ decode : (Fin (Fintype.card ι) → ZMod 2) → (κ → ZMod 2) → (ι → ZMod 2),
        ∀ x d, decode (encode (Q.mulVec x + d)) d = x := by
  have hsurj : Function.Surjective Q.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hQ
  have hs' : Saturated ({z} : Set (ι → ZMod 2)) (LinearMap.ker Q.mulVecLin) := by
    rwa [orthogonal_rowSpace] at hs
  let q : (ι → ZMod 2) ≃ₗ[ZMod 2] (κ → ZMod 2) :=
    LinearEquiv.ofBijective Q.mulVecLin ⟨saturated_singleton_injective Q.mulVecLin z hs', hsurj⟩
  have hdim : Fintype.card κ = Fintype.card ι := by
    simpa only [Module.finrank_pi, Module.finrank_self, mul_one] using q.finrank_eq.symm
  let e : (κ → ZMod 2) ≃ (Fin (Fintype.card ι) → ZMod 2) :=
    q.symm.toEquiv.trans (Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl (ZMod 2)))
  refine ⟨hdim, e, (fun bits d => q.symm (e.symm bits - d)), ?_⟩
  intro x d
  change q.symm (e.symm (e (Q.mulVec x + d)) - d) = x
  rw [e.symm_apply_apply]
  have heq : Q.mulVec x + d - d = Q.mulVec x := by abel
  rw [heq]
  exact q.symm_apply_apply x

end
end PaperMath
