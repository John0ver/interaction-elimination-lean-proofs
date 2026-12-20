module

public import PaperMath.Common.RankCoupling

/-! J.44 under the uniform prior. Keep the equality of actual stopped counts on every world and the finite expectation of the rank-label fee. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open scoped Classical
open RankLesson Transcript Transcript.Protocol MeasureTheory Bridge PaperMath.Advice
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger) {δ : ℝ}

/-- Fixed h paid bits and the unconditioned observation count.
No integrability of the old communication enters this expression. -/
def labelFee (w γ : ℝ) (x : ι → ZMod 2) (z : Sample A E ι) :=
  γ * (X.M.rank:ℝ) + w * C.readCount x z

theorem label_integral (hf : C.FiniteReads) (w γ : ℝ) (x : ι → ZMod 2) :
    Integrable (C.labelFee w γ x) X.μ ∧
      (∫ z, C.labelFee w γ x z ∂X.μ) =
        γ * X.M.rank + w * ∑ i, C.meanQueries x i := by
  have hr : Integrable (C.readCount x) X.μ := integrable_finsetSum _ fun i _ => hf x i
  refine ⟨(integrable_const _).add (hr.const_mul w),?_⟩
  unfold labelFee
  rw [integral_add (integrable_const _) (hr.const_mul w),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have he : (∫ z, C.readCount x z ∂X.μ) = ∑ i, C.meanQueries x i :=
    integral_finsetSum _ fun i _ => hf x i
  rw [integral_const_mul,he]

theorem label_uniform (hf : C.FiniteReads) (w γ : ℝ) :
    (∑ x, ∫ z, C.labelFee w γ x z ∂X.μ) / Fintype.card (ι → ZMod 2) =
      γ * X.M.rank + w * C.uniformReads := by
  simp_rw [(fun x => (C.label_integral hf w γ x).2)]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,add_div,mul_comm (Fintype.card _ : ℝ),
    mul_div_cancel_right₀ _ (by positivity),uniformReads,mul_div_assoc]

/-- An actual independent subset of the rows witnesses all parts at once.
The observation inequality uses the rank-indexed version of H.3. -/
theorem appendix_J44_joint [Finite ρ] (hR : 16 ≤ Fintype.card ι)
    (he : δ ≤ 1/8) (hrisk : X.Reliable δ) (hf : C.FiniteReads)
    (hc : ∀ x, ∀ᵐ z ∂X.μ, ∃ H, endpoint C x z H) :
    ∃ (j : Fin X.M.rank ↪ ρ) (L : Label X.M),
      L.Q = X.M.submatrix j id ∧ (∀ r, L.encode r = r ∘ j) ∧
      (∀ x, X.rankData L x = X.originalData x) ∧
      (∀ x, ∀ᵐ z ∂X.μ, ∃ n H, (X.rankData L x z n).2 = some (H,C.reads x z)) ∧
      (∀ x, X.μ.real {z | ¬ ∃ n H o, (X.rankData L x z n).1 =
        some (.chosen (X.answer x 0) H o)} ≤ δ) ∧
      (∀ w γ, (∑ x, ∫ z, C.labelFee w γ x z ∂X.μ) / Fintype.card (ι → ZMod 2) =
        γ * X.M.rank + w * C.uniformReads) ∧
      target (Fintype.card ι) X.M.rank ≤ 16*C.uniformReads+1 := by
  obtain ⟨j,L,hQ,_,hE,_⟩ := select_rows X.M
  refine ⟨j,L,hQ,hE,X.rank_data_eq L,rank_ends L C hc,?_,C.label_uniform hf,?_⟩
  · intro x
    rw [X.rank_error L]
    exact hrisk x
  · have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by omega)
    have h := C.covered_success hr he hrisk (X.rank_cover L) (d := 0) le_rfl
      (fun _ => Or.inl trivial) (.inl rfl) hf (by norm_num)
    refine tradeoff (b := X.M.rank) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by linarith [Nat.cast_nonneg (α := ℝ) X.M.rank]) (cut_upper C.uniformReads_nonneg) ?_
    simpa only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using h

end
end PaperMath.Observation.Experiment.Ledger
