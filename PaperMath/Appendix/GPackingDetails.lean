module

public import PaperMath.Appendix.G1

/-! The explicit floor radius and the full chain of inequalities G.3–G.5. -/
@[expose] public section
namespace PaperMath.Packing
noncomputable section
open scoped Classical


variable {ι : Type*} [Fintype ι]

/-- G.3 with the prescribed integer and the stronger 1/6 margin used there. -/
theorem radius (r : ℕ) (M : ℝ) (hr : 24 ≤ r) (hM : 0 ≤ M)
    (hsmall : M < (r:ℝ)/24) :
    let u := (r:ℝ) / (12 * (M+1))
    let t := ⌊u⌋₊
    1 < u ∧ u/2 ≤ t ∧ (t:ℝ) ≤ u ∧ 1 ≤ t ∧ t ≤ r ∧
      2 * t * M / (r:ℝ) ≤ 1/6 ∧ 12 * (M+1) ≤ (r:ℝ) / t := by
  intro u t
  have hr' : (24:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hd : 0 < 12 * (M+1) := by positivity
  have hu : 1 < u := (lt_div_iff₀ hd).mpr (by linarith)
  have hut : u < (t:ℝ)+1 := Nat.lt_floor_add_one u
  have htu : (t:ℝ) ≤ u := Nat.floor_le (by linarith)
  have ht : 1 ≤ t := (Nat.le_floor_iff (by linarith : 0 ≤ u)).mpr (by simpa using hu.le)
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hm := (le_div_iff₀ hd).mp htu
  have htr : (t:ℝ) ≤ r := by nlinarith
  refine ⟨hu,by linarith,htu,ht,by exact_mod_cast htr,?_,?_⟩
  · rw [div_le_iff₀ hr0]
    linarith
  · rw [le_div_iff₀ (by linarith : (0:ℝ) < t)]
    linarith

/-- Keep the middle binomial coefficient in G.4. -/
theorem binomial (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (t : ℕ) (ht : 1 ≤ t) (htr : t ≤ Fintype.card ι)
    (hsmall : 6 * (t:ℝ) * certificateMass a ≤ (Fintype.card ι:ℝ)) :
    (t:ℝ) * Real.logb 2 ((Fintype.card ι:ℝ) / t) ≤
      Real.logb 2 ((Fintype.card ι).choose t:ℝ) ∧
    Real.logb 2 ((Fintype.card ι).choose t:ℝ) ≤
      (Fintype.card ι - Module.finrank (ZMod 2) D:ℕ) + (1:ℝ) := by
  have htpos : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hrpos : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (show 0 < Fintype.card ι from ht.trans htr)
  have hlow := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < ((Fintype.card ι:ℝ)/t)^t) (pow_div_le_choose (Fintype.card ι) t htr)
  have hupp := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show 0 < ((Fintype.card ι).choose t:ℝ) by exact_mod_cast Nat.choose_pos htr)
    (show ((Fintype.card ι).choose t:ℝ) ≤
        (2:ℝ)^(Fintype.card ι - Module.finrank (ZMod 2) D + 1) by
      exact_mod_cast choose_le_pow_codimension_add_one D ha t ht htr hsmall)
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one,
    Nat.cast_add,Nat.cast_one] using And.intro hlow hupp

theorem appendix_G3_G5 (D : Submodule (ZMod 2) (ι → ZMod 2))
    {a : ι → ℝ} (ha : IsCertificate 0 (D : Set (ι → ZMod 2)) a)
    (hr : 24 ≤ Fintype.card ι) (hsmall : certificateMass a < (Fintype.card ι:ℝ)/24) :
    let M := certificateMass a
    let r := Fintype.card ι
    let t := ⌊(r:ℝ) / (12 * (M+1))⌋₊
    (r:ℝ) / (24 * (M+1)) * Real.logb 2 (M+2) ≤
      (r:ℝ) / (24 * (M+1)) * Real.logb 2 (12 * (M+1)) ∧
    (r:ℝ) / (24 * (M+1)) * Real.logb 2 (12 * (M+1)) ≤
      (t:ℝ) * Real.logb 2 ((r:ℝ)/t) ∧
    (t:ℝ) * Real.logb 2 ((r:ℝ)/t) ≤ Real.logb 2 (r.choose t:ℝ) ∧
    Real.logb 2 (r.choose t:ℝ) ≤ (r - Module.finrank (ZMod 2) D:ℕ) + (1:ℝ) := by
  intro M r t
  have hM : 0 ≤ M := ha.mass_nonneg
  have hr0 : 0 < (r:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 24) (by exact_mod_cast hr)
  obtain ⟨_,hlo,_,ht,htr,hsmall',hratio⟩ := radius r M hr hM hsmall
  have hm : 6 * (t:ℝ) * M ≤ r := by
    have hs := (div_le_iff₀ hr0).mp hsmall'
    change 2 * (t:ℝ) * M ≤ _ at hs
    linarith
  refine ⟨?_,?_,binomial D ha t ht htr hm⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)) (by positivity)
  · refine mul_le_mul ?_ (Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio)
      (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
    rw [show (r:ℝ) / (24 * (M+1)) = (r:ℝ) / (12 * (M+1)) / 2 by field_simp; ring]
    exact hlo

end
end PaperMath.Packing
