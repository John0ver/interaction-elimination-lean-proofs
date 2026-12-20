module

public import PaperMath.Common.TranslateResidual

/-! F.7. Full cover at the logarithmic cutoff, and twice the binary rank bound. -/
@[expose] public section
namespace PaperMath.TranslateAverage
noncomputable section
open scoped Classical


theorem covers_of_count {H : Type*} [Fintype H] [AddCommGroup H] {n : ℕ}
    (D : Finset H) (v : Fin n → H) (hv : largest D Finset.univ v)
    (hc : Fintype.card H * (Fintype.card H - D.card)^n < (Fintype.card H)^n) :
    ∀ x : H, ∃ i : Fin n, x - v i ∈ D := by
  intro x
  by_contra! hn
  have hx : x ∈ leftover D Finset.univ v n := by simp [leftover,hn]
  have hp := Finset.card_pos.mpr ⟨x,hx⟩
  have hh := remaining D Finset.univ v hv
  rw [Finset.card_univ] at hh
  exact (hc.not_ge ((Nat.le_mul_of_pos_left _ hp).trans hh))

theorem cover {H : Type*} [Fintype H] [AddCommGroup H]
    (D : Finset H) (hD : D.Nonempty) :
    let M := Nat.ceil ((Real.log (Fintype.card H : ℝ) + 1) *
      (Fintype.card H : ℝ) / (D.card : ℝ))
    ∃ v : Fin M → H, largest D Finset.univ v ∧ ∀ x : H, ∃ i : Fin M, x - v i ∈ D := by
  let M := Nat.ceil ((Real.log (Fintype.card H : ℝ) + 1) *
    (Fintype.card H : ℝ) / (D.card : ℝ))
  obtain ⟨v,hv⟩ := exists_largest D Finset.univ M
  refine ⟨v,hv,?_⟩
  apply covers_of_count D v hv
  have hN : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  have hdN : (D.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ D
  have h := translate_cover_count_strict hN hd hdN
  change (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - (D.card : ℝ)) ^ M <
    (Fintype.card H : ℝ) ^ M at h
  have hcast : ((Fintype.card H * (Fintype.card H - D.card) ^ M : ℕ) : ℝ) <
      ((Fintype.card H ^ M : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Finset.card_le_univ D)] using h
  exact_mod_cast hcast


theorem binary_bound {H : Type*} [Fintype H] [AddCommGroup H]
    (D : Finset H) (hD : D.Nonempty) {h : ℕ} (he : Fintype.card H = 2^h) :
    ∃ n : ℕ, (n:ℝ) ≤ 2 * ((h:ℝ)+1) * (2:ℝ)^h / D.card ∧
      ∃ v : Fin n → H, largest D Finset.univ v ∧ ∀ x, ∃ i, x - v i ∈ D := by
  refine ⟨_,?_,cover D hD⟩
  have hd : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hu : (D.card:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast (D.card_le_univ.trans_eq he)
  rw [he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [hu,mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ (h:ℝ)*2^h),show 0 ≤ (h:ℝ)*2^h by positivity]

end
end PaperMath.TranslateAverage
