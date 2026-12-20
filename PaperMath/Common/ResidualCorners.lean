module

public import PaperMath.Appendix.K1

/-! Lemma K.1. Exact boundary examples and the two maxima in (K.3). -/
@[expose] public section
namespace PaperMath.ResidualChecks
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- The empty matrix is also admissible in dimension zero. -/
theorem empty_choice (ι : Type*) [Fintype ι] :
    let H : Matrix (Fin 0) ι (ZMod 2) := 0
    rowSpace H = ⊥ ∧ LinearIndependent (ZMod 2) H.row ∧ H.rank = 0 ∧
    IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) (fun _ => 1) ∧
    (H.rank : ℝ) + certificateMass (fun _ : ι => 1) = Fintype.card ι := by
  intro H
  have h : rowSpace H = ⊥ := by simp [rowSpace]
  have hi : LinearIndependent (ZMod 2) H.row := by
    exact Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 i
  have hr : H.rank = 0 := by simp [H]
  exact ⟨h,hi,hr,allOnes_certificate _ _,by simp [hr,certificateMass]⟩

/-- The identity check and zero vector give the other one-dimensional choice. -/
theorem identity_choice (ι : Type*) [Fintype ι] [DecidableEq ι] :
    let H : Matrix ι ι (ZMod 2) := 1
    rowSpace H = ⊤ ∧ LinearIndependent (ZMod 2) H.row ∧
    IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (ι → ZMod 2)) (fun _ => 0) ∧
    (H.rank : ℝ) + certificateMass (fun _ : ι => 0) = Fintype.card ι := by
  intro H
  have hi : LinearIndependent (ZMod 2) H.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro g he i
    have h := congrFun he i
    simpa [H,Matrix.row,Finset.sum_apply, Matrix.one_apply] using h
  have h : rowSpace H = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H.row)) = _
    rw [finrank_span_eq_card hi,Module.finrank_pi]
  refine ⟨h,hi,?_,by simp [H,certificateMass]⟩
  simpa [H] using singleton_zero_certificate (0 : ι → ZMod 2)

theorem one_coordinate_cases (W : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Fintype.card ι = 1) :
    geometricG W = 1 ∧
    ((W = ⊥ ∧ tau 0 (orthogonal W : Set (ι → ZMod 2)) = 1) ∨
     (W = ⊤ ∧ tau 0 (orthogonal W : Set (ι → ZMod 2)) = 0)) := by
  refine ⟨residual_one_dimension_G W hr,?_⟩
  by_cases hw : W = ⊥
  · exact Or.inl ⟨hw, by simp [hw,tau_univ,hr]⟩
  have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hw)
  have hd := W.finrank_le
  have htop : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,hr] at hd ⊢
    omega
  have h : orthogonal (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊥ := by
    rw [← orthogonal_bot,orthogonal_orthogonal]
  exact Or.inr ⟨htop,by simp [htop,h]⟩

theorem lower_K3 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    max (tau 0 (orthogonal W : Set (ι → ZMod 2)))
      ((1/128:ℝ) * residualScale (Fintype.card ι)) ≤
    max (tau 0 (orthogonal W : Set (ι → ZMod 2)))
      (geometricG (⊤ : Submodule (ZMod 2) (ι → ZMod 2))) ∧
    max (tau 0 (orthogonal W : Set (ι → ZMod 2)))
      (geometricG (⊤ : Submodule (ZMod 2) (ι → ZMod 2))) ≤ geometricG W := by
  refine ⟨max_le_max le_rfl ?_,residual_geometric_lower_max W⟩
  unfold residualScale
  linarith [geometricG_packing_lower (⊤ : Submodule (ZMod 2) (ι → ZMod 2))]

end
end PaperMath.ResidualChecks
