module

public import PaperMath.Common.LinearPacking

/-! Uniform subset weights in the proof of Lemma G.1 on physical page 56. -/
@[expose] public section
namespace PaperMath.Packing
noncomputable section
open scoped Classical


variable {ι : Type*} [Fintype ι]

theorem half_le_twice {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ i ∈ S, f i = S.card * b) :
    S.card ≤ 2 * (S.filter fun i => f i ≤ 2*b).card := by
  rcases hb.eq_or_lt with he|hp
  · have hall (i) (hi : i ∈ S) : f i ≤ 2*b := by
      have h1 := (Finset.single_le_sum hf hi).trans_eq h
      rw [← he] at *
      simpa using h1
    rw [Finset.filter_true_of_mem hall]
    omega
  have hpt (i) (hi : i ∈ S) : 2*b ≤ f i + if f i ≤ 2*b then 2*b else 0 := by
    split <;> linarith [hf i hi]
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,h,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  have ht : (S.card:ℝ) ≤ 2 * ((S.filter fun i => f i ≤ 2*b).card:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  exact_mod_cast ht

/-- The exact mean and median estimate used between G.2 and G.3.
Zero weights, including a zero total, are admitted. -/
theorem uniform_subset (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℕ)
    (ht : 1 ≤ t) (htr : t ≤ Fintype.card ι) :
    let S := (Finset.univ : Finset ι).powersetCard t
    let m := (t:ℝ) * certificateMass a / Fintype.card ι
    (∑ s ∈ S, ∑ i ∈ s, a i) / (S.card:ℝ) = m ∧
    (Fintype.card ι).choose t ≤
      2 * (S.filter fun s => (∑ i ∈ s, a i) ≤ 2*m).card := by
  intro S m
  have hr : 0 < (Fintype.card ι:ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι from ht.trans htr)
  have hc : S.card = (Fintype.card ι).choose t := by simp [S]
  have hS : 0 < (S.card:ℝ) := by rw [hc]; exact_mod_cast Nat.choose_pos htr
  have hc' := Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (t - 1)
  simp only [Nat.sub_add_cancel (ht.trans htr),Nat.sub_add_cancel ht] at hc'
  have hn : (Fintype.card ι:ℝ) * ((Fintype.card ι - 1).choose (t-1):ℝ) =
      (S.card:ℝ) * t := by rw [hc]; exact_mod_cast hc'
  have hm : 0 ≤ certificateMass a := Finset.sum_nonneg fun i _ => ha i
  have hs : (∑ s ∈ S, ∑ i ∈ s, a i) = S.card * m := by
    unfold S
    rw [sum_powersetCard_coordinate_mass t ht]
    change ((Fintype.card ι - 1).choose (t - 1):ℝ) * certificateMass a = (S.card:ℝ) * m
    unfold m
    rw [← mul_div_assoc,eq_div_iff hr.ne',← mul_assoc,← hn]
    ring
  refine ⟨?_,?_⟩
  · rw [hs,mul_div_cancel_left₀ _ hS.ne']
  · rw [← hc]
    exact half_le_twice S (fun s => ∑ i ∈ s, a i)
      (fun _ _ => Finset.sum_nonneg fun i _ => ha i) (by unfold m; positivity) hs

end
end PaperMath.Packing
