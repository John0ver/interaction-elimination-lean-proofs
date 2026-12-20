module

public import PaperMath.Common.AcquisitionEntropy

/-! Finite information inequalities H.5 and H.7. A recorded success
flag lets the conditional entropy be charged only on failures.
The count bound in AcquisitionAverage handles arbitrary tape laws. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open FiniteConditioning TranscriptEntropy PrefixCommunication
open scoped Classical
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {R : ℕ} {δ : ℝ}
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)

def information (X : Ω → α) (g : Ω → β) :=
  (finiteEntropy (marginal p X) - ∑ b, marginal p g b *
    finiteEntropy (conditional p g X b)) / Real.log 2

include hp in
theorem info_le (X : Ω → α) (g : Ω → β) :
    information p X g ≤ finiteEntropy (marginal p g) / Real.log 2 := by
  rw [information,conditional_entropy_identity hp]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hh := entropy_eq_of_fibers p (fun w => (X w,g w)) (fun w => (g w,X w))
    (fun x y => by simp [and_comm])
  linarith only [hh,entropy_joint_ge hp X g]

include hp hs in
theorem appendix_H5 (X : Ω → α) (g : Ω → β) (ok : β → Prop)
    (hc : Fintype.card α = 2^R) (hu : ∀ a, marginal p X a = (1/2:ℝ)^R)
    (hd : 0 ≤ δ) (he : δ ≤ 1/8)
    (herr : ∑ w, p w * (if ok (g w) then (0:ℝ) else 1) ≤ δ)
    (hrec : ∀ x y, g x = g y → ok (g x) → X x = X y) :
    (R:ℝ) - entropy δ - δ*R ≤ information p X g := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hx : finiteEntropy (marginal p X) = R * Real.log 2 := by
    rw [entropy_marginal]
    simp only [hu,log_half_pow,neg_mul,neg_neg,← Finset.sum_mul,hs,one_mul]
  have hl (b) : marginal p g b * finiteEntropy (conditional p g X b) ≤
      marginal p g b * ((if ok b then (0:ℝ) else 1) * ((R:ℝ) * Real.log 2)) := by
    by_cases hz : marginal p g b = 0
    · simp [hz]
    have hsum := conditional_sum p g X b hz
    apply mul_le_mul_of_nonneg_left _ (marginal_nonneg hp g b)
    split_ifs with hok
    · rw [zero_mul]
      have hex : ∃ w, g w = b := by
        by_contra! h
        exact hz (by simp [marginal,h])
      obtain ⟨w,rfl⟩ := hex
      apply le_of_eq
      apply finiteEntropy_eq_zero_of_singleton_support _ (X w) hsum
      intro a ha
      unfold conditional
      rw [show marginal p (fun z => (g z,X z)) (g w,a) = 0 from ?_,zero_div]
      apply Finset.sum_eq_zero
      intro z _
      exact ite_eq_right fun h => ha ((Prod.mk.inj h).2.symm.trans
        (hrec z w (Prod.mk.inj h).1 (by rw [(Prod.mk.inj h).1]; exact hok)))
    · have h := finiteEntropy_le_log_card _ (conditional_nonneg hp g X b) hsum
      rw [hc,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
      simpa using h
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => hl b
  rw [marginal_expect p g (fun b => (if ok b then (0:ℝ) else 1) * ((R:ℝ) * Real.log 2))] at h
  simp_rw [← mul_assoc] at h
  rw [← Finset.sum_mul,← Finset.sum_mul] at h
  rw [information,hx,le_div_iff₀ h2]
  have hn : 0 ≤ entropy δ := div_nonneg (Real.binEntropy_nonneg hd (by linarith)) h2.le
  linarith only [h,mul_le_mul_of_nonneg_right herr
    (show 0 ≤ (R:ℝ)*Real.log 2 by positivity),mul_nonneg hn h2.le]

include hp hs in
theorem appendix_H7 (X : Ω → α) {J : Type*} [Fintype J]
    (j : Ω → J) (w : Ω → List Bool) :
    information p X (fun x => (j x,label w x)) ≤
      finiteEntropy (marginal p j) / Real.log 2 +
        2 * (∑ x, p x * (w x).length) + 1 := by
  let q := fun c : ↥(codes w) => (1/2 : ℝ)^c.val.length
  have hq : ∑ c, q c ≤ 1 := by
    have h := (prefix_free w).finsetSum_one_div_card_pow_length_le_one
    norm_num only [Fintype.card_bool,Nat.cast_ofNat] at h
    exact (Finset.sum_coe_sort (codes w) (fun u => (1/2:ℝ)^u.length)).le.trans h
  have he (a) : marginal p j a * finiteEntropy (conditional p j (label w) a) ≤
      marginal p j a * ∑ c, conditional p j (label w) a c * (-Real.log (q c)) := by
    by_cases hz : marginal p j a = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left
      (entropy_le_cross _ q (conditional_nonneg hp _ _ _) (conditional_sum _ _ _ _ hz)
        (fun c => by unfold q; positivity) hq) (marginal_nonneg hp j a)
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => he a
  rw [conditional_entropy_identity hp,conditional_expect hp j (label w)
    (fun _ c => -Real.log (q c))] at h
  simp only [q,label,tag_length,log_half_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,neg_mul,neg_neg,← mul_assoc,← Finset.sum_mul] at h
  have hf (x : Ω) : p x * (2 * (w x).length + 1 : ℝ) = 2 * (p x * (w x).length) + p x := by ring
  simp_rw [hf,Finset.sum_add_distrib,← Finset.mul_sum,hs] at h
  apply (info_le p hp X _).trans
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [div_le_iff₀ h2,add_mul,add_mul,div_mul_cancel₀ _ h2.ne']
  simp only [label]
  linarith only [h]

end
end PaperMath.Acquisition
