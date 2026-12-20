module

public import PaperMath.Common.NonlinearCoordinateLifting
public import PaperMath.Appendix.G1

/-! The normalized observation matrix and the lifted cells in A.21. -/
@[expose] public section
namespace PaperMath.CellProof
noncomputable section
open scoped Classical


variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {W : Submodule (ZMod 2) (ι → ZMod 2)}

abbrev Other (a : κ ↪ ι) := {i // i ∉ Set.range a}

def offMatrix (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2)) :
    Matrix κ (Other a) (ZMod 2) :=
  Matrix.of fun k i => (e.symm (Pi.single k 1)).val i.val

theorem systematic (a : κ ↪ ι) (e : W ≃ₗ[ZMod 2] (κ → ZMod 2))
    (he : ∀ (w : W) k, e w k = w.val (a k)) (x : ι → ZMod 2) :
    informationObservation e x =
      x ∘ a + (offMatrix a e).mulVec (fun i => x i.val) := by
  let u := x ∘ a
  let y := x - informationSection a u
  have h : informationObservation e x = u + informationObservation e y := by
    unfold y
    rw [map_sub,informationObservation_section a e he,add_sub_cancel]
  rw [h]
  apply congrArg (u + ·)
  funext k
  let v := (e.symm (Pi.single k 1)).val
  change dotProduct v y = ∑ i : Other a, v i.val * x i.val
  have hy (i) : v i * y i = if i ∉ Set.range a then v i * x i else 0 := by
    by_cases hi : i ∈ Set.range a
    · rcases hi with ⟨l,rfl⟩
      simp [y,u]
    · simp [y,hi,informationSection_off a u hi]
  unfold dotProduct
  simp_rw [hy]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := fun i => i ∉ Set.range a) (by simp) (fun i => v i * x i)

/-- The same information columns and residual matrix work simultaneously
for all nonempty cells D, including the trivial cases h = 0 and h = r. -/
theorem appendix_A21 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    let h := Module.finrank (ZMod 2) W
    let d := Fintype.card ι - h
    ∃ (I : Fin h ↪ ι) (B : Matrix (Fin h) (Other I) (ZMod 2)),
      ∀ D : Set (Fin h → ZMod 2), D.Nonempty →
      let f := fun x : ι → ZMod 2 => x ∘ I + B.mulVec (fun j => x j.val)
      let C := f ⁻¹' D
      AdmissibleCell W C ∧ C.toFinset.card = 2^d * D.toFinset.card ∧
      cellDeficit C = cellDeficit D ∧
      (∀ x, tau x C ≤ (d:ℝ) + tau (f x) D) ∧
      meanCertificate C ≤ (d:ℝ) + meanCertificate D := by
  intro h d
  obtain ⟨a,e,he⟩ := exists_informationCoordinates W
  refine ⟨a,offMatrix a e,?_⟩
  intro D hD f C
  have hf : f = informationObservation e := funext fun x => (systematic a e he x).symm
  have hC : C = informationCell e D := by unfold C; rw [hf]; rfl
  have hn : Module.finrank (ZMod 2) (orthogonal W) ≤ Fintype.card ι := by
    simpa using (orthogonal W).finrank_le
  have hd : Module.finrank (ZMod 2) (orthogonal W) = d := by
    have hc := orthogonal_codimension W
    unfold d h
    omega
  have hh : h ≤ Fintype.card ι := by simpa using W.finrank_le
  have hcast : (d:ℝ) = (Fintype.card ι:ℝ) - h := Nat.cast_sub hh
  rw [hC,hf,hcast]
  refine ⟨⟨informationCell_nonempty a e he hD,informationCell_saturated e D⟩,
    ?_,informationCell_deficit a e he hD,?_,?_⟩
  · rw [card_informationCell a e he,card_binarySubspace,hd,mul_comm]
    apply congrArg (fun k : ℕ => 2 ^ d * k)
    simp only [Set.toFinset_card]
    have hc (d₁ d₂ : Fintype ↥D) : @Fintype.card ↥D d₁ = @Fintype.card ↥D d₂ := by
      rw [Subsingleton.elim d₁ d₂]
    exact hc _ _
  · intro x
    simpa only [Fintype.card_fin,h] using informationCell_tau_le a e he D x
  · simpa only [Fintype.card_fin,h] using informationCell_mean_le a e he hD

end
end PaperMath.CellProof
