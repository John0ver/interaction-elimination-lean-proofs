module

public import PaperMath.Appendix.A2

/-! A.6 with the actual posterior masses and the uniform finite cube. -/
@[expose] public section
namespace PaperMath.CellProof
noncomputable section
open scoped Classical


variable {α : Type*} [Fintype α]

/-- KL divergence in nats from the uniform law, with the zero-mass convention. -/
def uniformKL (p : α → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / (1 / (Fintype.card α : ℝ)))

theorem uniformKL_eq (p : α → ℝ) (hs : ∑ x, p x = 1) :
    uniformKL p = Real.log (Fintype.card α : ℝ) - finiteEntropy p := by
  have hn : Nonempty α := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp at hs
  have hcard : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  have h (x : α) : p x * Real.log (p x / (1 / (Fintype.card α:ℝ))) =
      p x * Real.log (Fintype.card α:ℝ) - Real.negMulLog (p x) := by
    by_cases hz : p x = 0
    · simp [hz]
    rw [Real.log_div hz (by positivity),one_div,Real.log_inv,Real.negMulLog]
    ring
  rw [uniformKL,finiteEntropy]
  simp only [h,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]

/-- Coarsen to membership in G by bounding entropy separately on both fibers. -/
theorem uniformKL_event (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (G : Finset α) (hG : G.Nonempty) :
    (∑ x ∈ G, p x) * Real.log (1 / ((G.card:ℝ) / (Fintype.card α:ℝ))) - Real.log 2 ≤
      uniformKL p := by
  have hn : 0 < (G.card:ℝ) := by exact_mod_cast hG.card_pos
  have hcard : (G.card:ℝ) ≤ Fintype.card α := by exact_mod_cast G.card_le_univ
  have hN := hn.trans_le hcard
  have hsum : (∑ x ∈ G, p x) + (∑ x ∈ Gᶜ, p x) = 1 := by
    rw [Finset.sum_add_sum_compl, hs]
  have hcomp : (∑ x ∈ Gᶜ, p x) = 1 - ∑ x ∈ G, p x := by linarith
  have hn' : 0 ≤ 1 - ∑ x ∈ G, p x := by
    rw [← hcomp]
    exact Finset.sum_nonneg fun x _ => hp x
  have hlog : Real.log (Gᶜ.card : ℝ) ≤ Real.log (Fintype.card α : ℝ) := by
    by_cases hz : Gᶜ.card = 0
    · simpa [hz] using Real.log_natCast_nonneg (Fintype.card α)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
        (by exact_mod_cast Gᶜ.card_le_univ)
  have h := add_le_add (sum_negMulLog_le_mass_log_card G p (fun x _ => hp x))
    (sum_negMulLog_le_mass_log_card Gᶜ p (fun x _ => hp x))
  rw [Finset.sum_add_sum_compl,hcomp] at h
  change finiteEntropy p ≤ _ at h
  have hh : Real.negMulLog (∑ x ∈ G, p x) +
      Real.negMulLog (1 - ∑ x ∈ G, p x) ≤ Real.log 2 := by
    rw [← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    exact Real.binEntropy_le_log_two
  rw [uniformKL_eq p hs,one_div,Real.log_inv,Real.log_div hn.ne' hN.ne']
  linarith only [h, hh, mul_le_mul_of_nonneg_left hlog hn']

variable {ι : Type*} [Fintype ι]

/-- Equation A.6, including the original intermediate KL terms. -/
theorem appendix_A6 (p : (ι → ZMod 2) → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (G : Finset (ι → ZMod 2)) (hhalf : 1/2 ≤ ∑ x ∈ G, p x) :
    let μ := (G.card:ℝ) / (2:ℝ)^(Fintype.card ι)
    posteriorDeficit p * Real.log 2 = uniformKL p ∧
    (∑ x ∈ G, p x) * Real.log (1 / μ) - Real.log 2 ≤ uniformKL p ∧
    1/2 * Real.log (1 / μ) - Real.log 2 ≤ (∑ x ∈ G, p x) * Real.log (1 / μ) - Real.log 2 := by
  have hG : G.Nonempty := by
    by_contra! h
    norm_num [h] at hhalf
  have hcard : (Fintype.card (ι → ZMod 2):ℝ) = (2:ℝ)^Fintype.card ι := by
    rw [Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  have hm : (G.card:ℝ) ≤ (2:ℝ)^Fintype.card ι := by
    rw [← hcard]; exact_mod_cast G.card_le_univ
  have hg : 0 < (G.card:ℝ) := by exact_mod_cast hG.card_pos
  refine ⟨?_,?_,?_⟩
  · rw [uniformKL_eq p hs,log_card_binaryWords,posteriorDeficit,entropyBits,sub_mul,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  · simpa only [hcard] using uniformKL_event p hp hs G hG
  · exact sub_le_sub (mul_le_mul_of_nonneg_right hhalf
      (Real.log_nonneg ((one_le_div (by positivity)).mpr
        ((div_le_one (by positivity)).mpr hm)))) le_rfl

end
end PaperMath.CellProof
