module

public import PaperMath.Common.RoundedShift

/-! F.7. A maximum-cover translate at each step, the first index containing the record, and the preselected rational certificates after the offset. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def FirstLabel (Q : Matrix κ ι (ZMod 2)) (C : Set (ι → ZMod 2)) {B : ℕ}
    (encode : (κ → ZMod 2) → (Fin B → ZMod 2)) : Prop :=
  let D := (Q.mulVecLin '' uniformGoodRoots C).toFinset
  ∃ (M : ℕ) (v : Fin M → (κ → ZMod 2)), TranslateAverage.largest D Finset.univ v ∧
    ∃ (hv : ∀ t, ∃ i, t - v i ∈ D) (e : Fin M ↪ (Fin B → ZMod 2)),
      encode = e ∘ firstCoverIndex D v hv

theorem first_lesson (Q : Matrix κ ι (ZMod 2)) (hQ : Q.rank = Fintype.card κ)
    (hr : 1 ≤ Fintype.card ι) :
    ∃ C, AdmissibleCell (rowSpace Q) C ∧
      (∀ D, AdmissibleCell (rowSpace Q) D → score C ≤ score D) ∧
    ∃ B : ℕ, (B:ℝ) ≤ cellDeficit C + Real.logb 2 ((Fintype.card ι:ℝ)+1) + 3 ∧
      (B:ℝ) ≤ 10 * geometricF (rowSpace Q) ∧
    ∃ enc : (κ → ZMod 2) → (Fin B → ZMod 2), FirstLabel Q C enc ∧
      (∀ x d, x ∈ offsetDecodedCell Q.mulVecLin enc (enc (Q.mulVec x + d)) d) ∧
      ∀ t d, Shifted C (offsetDecodedCell Q.mulVecLin enc t d) := by
  obtain ⟨C,hA,hmin,_,h1,h2⟩ := minimizer (rowSpace Q) hr
  have hC := hA.1
  have hs := hA.2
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
  obtain ⟨v,hgreedy,hv⟩ := TranslateAverage.cover D hD
  have hM : M ≤ Nat.ceil (((Fintype.card ι : ℝ) * Real.log 2 + 1) * 2 *
      (2 : ℝ) ^ Fintype.card ι / (C.toFinset.card : ℝ)) :=
    goodRoot_cover_size_le Q.mulVecLin hsurj hdim hC hs'
  have hc : 1 ≤ C.toFinset.card := (Set.toFinset_nonempty.mpr hC).card_pos
  have hcr : C.toFinset.card ≤ 2 ^ Fintype.card ι := by
    simpa only [Fintype.card_fun, ZMod.card] using Finset.card_le_univ C.toFinset
  obtain ⟨B, ⟨e⟩, hB⟩ := translate_cover_binary_encoding (Fintype.card ι) M C.toFinset.card hc hcr hM
  let index : (κ → ZMod 2) → Fin M := firstCoverIndex D v hv
  let encode := e ∘ index
  have hb : (B:ℝ) ≤ cellDeficit C + Real.logb 2 ((Fintype.card ι:ℝ)+1) + 3 := by
    simpa only [cellDeficit] using hB
  refine ⟨C,hA,hmin,B,hb,?_,encode,⟨M,v,hgreedy,hv,e,rfl⟩,
    fun x d => offsetDecodedCell_contains Q.mulVecLin encode x d,?_⟩
  · unfold cellObjective at h1
    linarith only [hb,h1,h2,meanCertificate_nonneg C,one_le_geometricF (rowSpace Q) hr,
      logb_dimension_le_geometricF (rowSpace Q) hr]
  intro t d
  by_cases hn : (offsetDecodedCell Q.mulVecLin encode t d).Nonempty
  · obtain ⟨z,hz⟩ := hn
    let j := index (Q.mulVecLin z + d)
    have he : e j = t := hz
    rw [← he]
    change Shifted C (offsetDecodedCell Q.mulVecLin (e ∘ index) (e j) d)
    rw [offsetDecodedCell_embedding]
    obtain ⟨a,_,ha⟩ := shifted_first Q.mulVecLin hsurj hs' v hv j d
    exact shifted_of_subset a ha
  · exact shifted_of_subset 0 fun z hz => (hn ⟨z,hz⟩).elim

end
end PaperMath.RationalVertex
