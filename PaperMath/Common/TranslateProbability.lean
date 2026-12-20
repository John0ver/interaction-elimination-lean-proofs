module

public import PaperMath.Appendix.D1
public import PaperMath.Common.FiniteProductLaw

/-! D.1. Independent uniform translates, exact fixed-point miss probability and the finite union bound. -/
@[expose] public section
namespace PaperMath.TranslateProbability
noncomputable section
open scoped Classical
open FiniteProductLaw


variable {H : Type*} [Fintype H] [AddCommGroup H]

def uniform (_ : H) : ℝ := 1 / (Fintype.card H:ℝ)

def miss (D : Finset H) (x v : H) : ℝ := if x-v ∈ D then 0 else 1

def covers (D : Finset H) {M : ℕ} (v : Fin M → H) : ℝ :=
  if ∀ x : H, ∃ i, x - v i ∈ D then 1 else 0

theorem total : ∑ x : H, uniform x = 1 := by
  have h : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  simp [uniform,h.ne']

theorem one_miss (D : Finset H) (x : H) :
    (∑ v, uniform v * miss D x v) =
      ((Fintype.card H:ℝ) - D.card)/Fintype.card H := by
  let e : H ≃ H := ⟨fun v => x-v,fun u => x-u,fun y => sub_sub_cancel x y,fun y => sub_sub_cancel x y⟩
  have h : (∑ v, miss D x v) = (Fintype.card H:ℝ) - D.card := by
    have he : (∑ v, miss D x v) = ∑ u : H, if u ∈ D then (0:ℝ) else 1 :=
      e.sum_comp (fun u => if u ∈ D then (0:ℝ) else 1)
    rw [he]
    have hf : (Finset.univ.filter fun u => u ∉ D) = Dᶜ := by ext; simp
    have ho (u : H) : (if u ∈ D then (0:ℝ) else 1) = (if u ∉ D then 1 else 0) := by by_cases h : u ∈ D <;> simp [h]
    simp only [ho,← Finset.sum_filter,hf,Finset.sum_const,
      nsmul_eq_mul,mul_one,Finset.card_compl,Nat.cast_sub (Finset.card_le_univ D)]
  simp only [uniform,← Finset.mul_sum,h]
  ring

theorem independent_miss (D : Finset H) (x : H) (M : ℕ) :
    expect uniform (fun v : Fin M → H => ∏ i, miss D x (v i)) =
      (((Fintype.card H:ℝ) - D.card) / Fintype.card H)^M := by
  rw [expect_product,one_miss]

theorem union (D : Finset H) (M : ℕ) :
    1 - expect uniform (covers D (M := M)) ≤
      (Fintype.card H:ℝ) * (((Fintype.card H:ℝ) - D.card) / Fintype.card H)^M := by
  have hp (x : H) : 0 ≤ uniform x := by unfold uniform; positivity
  have ha (v : Fin M → H) : 1 - covers D v ≤ ∑ x : H, ∏ i, miss D x (v i) := by
    have hn (x : H) : 0 ≤ ∏ i, miss D x (v i) := by
      apply Finset.prod_nonneg
      intro i _
      unfold miss
      split <;> norm_num
    unfold covers
    split
    · rw [sub_self]; exact Finset.sum_nonneg fun i _ => hn i
    · rename_i h
      push Not at h
      obtain ⟨x,hx⟩ := h
      apply le_trans _ (Finset.single_le_sum (s := Finset.univ) (fun u _ => hn u)
        (Finset.mem_univ x))
      simp [miss,hx]
  have h := expect_mono hp ha
  have he : expect uniform (fun v : Fin M → H => 1 - covers D v) =
      1 - expect uniform (covers D (M := M)) := by
    simp only [expect,mul_sub,mul_one,Finset.sum_sub_distrib,weight_sum total]
  rw [← he]
  refine h.trans_eq ?_
  simp only [expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ x, expect uniform (fun v : Fin M → H => ∏ i, miss D x (v i))) = _
  simp only [independent_miss,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem positive (D : Finset H) (hD : D.Nonempty) :
    let M := ⌈(Real.log (Fintype.card H:ℝ) + 1) * Fintype.card H / D.card⌉₊
    0 < expect uniform (covers D (M := M)) := by
  intro M
  have hN : (1:ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hN' : (0:ℝ) < Fintype.card H := by linarith
  have hd : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hle : (D.card:ℝ) ≤ Fintype.card H := by exact_mod_cast D.card_le_univ
  have hs : (Fintype.card H:ℝ) *
      (((Fintype.card H:ℝ) - D.card)/Fintype.card H)^M < 1 := by
    rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)]
    exact translate_cover_count_strict hN hd hle
  linarith [union D M]

end
end PaperMath.TranslateProbability
