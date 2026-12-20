module

public import PaperMath.Common.PaidEntropy
public import PaperMath.Common.RankSumLogBounds

/-! H.6–H.8. On each realization, use the paper's tagged code
on the successful worlds. Discarding all other words costs only
the entropy of the missing mass. This also permits private exits. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open PrefixCommunication TranscriptEntropy
open scoped Classical
variable {Ω : Type*} [Fintype Ω] {R : ℕ}

omit [Fintype Ω] in
theorem kraft (s : Finset Ω) (w : Ω → List Bool) (hi : Set.InjOn w s) :
    ∑ x ∈ s, (1/2:ℝ) ^ (tag (w x)).length ≤ 1 := by
  let c := fun x => tag (w x)
  have hp : InformationTheory.IsPrefixFree (↑(s.image c) : Set (List Bool)) := by
    intro v hv u hu h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hu
    exact congrArg tag (tag_prefix _ _ h)
  have h := hp.finsetSum_one_div_card_pow_length_le_one
  norm_num only [Fintype.card_bool,Nat.cast_ofNat] at h
  rw [Finset.sum_image] at h
  · exact h
  · intro x hx y hy he
    exact hi hx hy (tag_prefix _ _ ⟨[],(List.append_nil _).trans he⟩)

theorem entry (w : List Bool) (R : ℕ) :
    ((R:ℝ)+1) * Real.log 2 ≤
      2 * w.length * Real.log 2 + (2:ℝ)^R * (1/2:ℝ)^(tag w).length +
        (2 * Real.log 2 - 1) := by
  have h := mass_log_ratio_le (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 < (2:ℝ)^R by positivity) (show 0 < (1/2:ℝ)^(tag w).length by positivity)
  rw [Real.log_pow,log_half_pow,Real.log_one,one_mul] at h
  rw [tag_length] at h ⊢
  push_cast at h ⊢
  linarith

theorem successful_bound (s : Finset Ω) (w : Ω → List Bool) (hi : Set.InjOn w s)
    (hc : Fintype.card Ω = 2^R) :
    ((R:ℝ)+1)*s.card ≤ 2 * (∑ x ∈ s, ((w x).length:ℝ)) + 2 * Fintype.card Ω := by
  have h := Finset.sum_le_sum (s := s) fun x _ => entry (w x) R
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum] at h
  have hs : (s.card:ℝ) ≤ Fintype.card Ω := Nat.cast_le.mpr (Finset.card_le_univ _)
  have h1 : 0 ≤ 2 * Real.log 2 - 1 := by linarith [two_thirds_lt_log_two]
  have hk := mul_le_mul_of_nonneg_left (kraft s w hi) (show 0 ≤ (2:ℝ)^R by positivity)
  rw [hc,Nat.cast_pow,Nat.cast_ofNat] at hs ⊢
  apply (mul_le_mul_iff_left₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mp
  linarith only [h,hk,mul_le_mul_of_nonneg_right hs h1]

theorem charge (ok : Ω → Prop) [DecidablePred ok] (c : Ω → ℝ) (hn : ∀ x, 0 ≤ c x)
    (hc : Fintype.card Ω = 2^R)
    (w : Ω → List Bool) (hi : Set.InjOn w {x | ok x})
    (hl : ∀ x, ok x → ((w x).length:ℝ) = c x) :
    (∑ x, ((R:ℝ)+1) * (if ok x then (1:ℝ) else 0)) ≤
      2 * (∑ x, c x) + 2 * Fintype.card Ω := by
  let s := Finset.univ.filter ok
  have hs : Set.InjOn w s := hi.mono fun x hx => (Finset.mem_filter.mp hx).2
  have he : (∑ x, ((R:ℝ)+1) * (if ok x then (1:ℝ) else 0)) = ((R:ℝ)+1)*s.card := by
    simp only [← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,s]
  rw [he]
  apply (successful_bound s w hs hc).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_congr rfl (fun x hx => hl x (Finset.mem_filter.mp hx).2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hn x)

end
end PaperMath.Acquisition
