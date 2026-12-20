module

public import PaperMath.Common.BridgeExamples
public import PaperMath.Appendix.J5

/-! All-confidence majority on actual stopped protocols and the two bounds for sublinear expert rank. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees BoundedBlock Filter RankLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

theorem no_lesson (W : Workflow ι ρ m) (he : W.δ ≤ 1/8) :
    ∃ f ∈ (classes W).linear, worst f ≤
      64 * W.w * Fintype.card ι * Real.log ((Fintype.card ι:ℝ)/W.δ) := by
  let n := samples (Fintype.card ι) W.δ
  obtain ⟨h1,h2,_,_,_,hn⟩ := appendix_H21 W.large W.δpos he
  have h : (Fintype.card ι:ℝ) * Real.exp (-(n:ℝ)/32) ≤ W.δ :=
    (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by have := W.large; positivity))
  obtain ⟨hr,hf⟩ := Majority.feasible W n (samples_pos _ _) h
  refine ⟨_,Strategy.linear_mem _ hr (Majority.empty W n),(worst_le _).mpr ?_⟩
  intro x b
  apply (hf x b).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    W.wpos.le).trans_eq (by ring)

theorem available (W : Workflow ι ρ m) (he : W.δ ≤ 1/8) :
    (classes W).linear.Nonempty ∧ (classes W).initial.Nonempty ∧ (classes W).ongoing.Nonempty := by
  obtain ⟨f,hf,_⟩ := no_lesson W he
  have hi := (classes W).linear_initial hf
  exact ⟨⟨_,hf⟩,⟨_,hi⟩,⟨_,(classes W).initial_ongoing hi⟩⟩

section Sublinear
variable {R : ℕ} {W : Workflow (Fin R) ρ 1} {ε : ℝ}
theorem sublinear_upper (W : Workflow (Fin R) ρ 1) (hd : W.δ = 1/8) (hp : W.Matched) :
    ∃ f ∈ (classes W).linear, worst f ≤ 128 * W.γ * R * Real.log R := by
  have hr : 16 ≤ R := by simpa using W.large
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have ht : 0 < (R:ℝ) := by linarith
  have hw := (fixed_prices W.wpos (by rw [Workflow.L,hd]) hp).2
  obtain ⟨f,hf,hv⟩ := no_lesson W hd.le
  refine ⟨f,hf,?_⟩
  rw [Fintype.card_fin,hd] at hv
  have hl := Real.log_le_log (by positivity : (0:ℝ)<R/(1/8:ℝ))
    (by nlinarith : (R:ℝ)/(1/8:ℝ) ≤ (R:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hnl : 0 ≤ Real.log R := by linarith [(Acquisition.logs hr).1]
  have h1 := mul_le_mul_of_nonneg_left hl (mul_pos W.wpos ht).le
  have h2 := mul_le_mul_of_nonneg_right hw (mul_nonneg ht.le hnl)
  apply hv.trans
  linarith only [h1,h2]

theorem appendix_J45 [Finite ρ] (he' : ε < 1) (hr : Large ε R)
    (hh : (W.M.rank:ℝ) ≤ (R:ℝ)^(1-ε)) (hd : W.δ = 1/8) (hp : W.Matched) :
    let S := classes W
    ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ S.ad ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ 128 * W.γ * R * Real.log R := by
  obtain ⟨f,hf,hu⟩ := sublinear_upper W hd hp
  exact bounds (fun _ Z => Z.sublinear_lower he' hr hh hd hp) hf hu

theorem appendix_J5 [Finite ρ] (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ R : ℕ in atTop, ∀ W : Workflow (Fin R) ρ 1,
      (W.M.rank:ℝ) ≤ (R:ℝ)^(1-ε) → W.δ = 1/8 → W.Matched →
      let S := classes W
      ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ S.ad ∧
      S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ 128 * W.γ * R * Real.log R := by
  filter_upwards [eventually_large he] with R hr
  intro W hh hd hp
  exact appendix_J45 he' hr hh hd hp

end Sublinear

end
end PaperMath.Bridge
