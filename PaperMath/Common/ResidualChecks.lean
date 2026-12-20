module

public import PaperMath.Common.ResidualGeometry
public import PaperMath.Common.FiniteProductLaw
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Choose.Bounds

/-! Small collections of available binary checks, for equations K.5--K.6. -/

@[expose] public section
namespace PaperMath
namespace ResidualChecks
noncomputable section
open scoped Classical
open FiniteProductLaw

variable {ι : Type*} [Fintype ι]

theorem binaryScalar_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

def uniformRowWeight (W : Submodule (ZMod 2) (ι → ZMod 2)) (_w : W) : ℝ :=
  (Fintype.card W : ℝ)⁻¹

theorem uniformRowWeight_nonneg (W : Submodule (ZMod 2) (ι → ZMod 2)) (w : W) :
    0 ≤ uniformRowWeight W w := by unfold uniformRowWeight; positivity

theorem uniformRowWeight_sum (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∑ w : W, uniformRowWeight W w = 1 := by
  have hcard : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformRowWeight, hcard]

def translateRow (W : Submodule (ZMod 2) (ι → ZMod 2)) (v : W) : W ≃ W where
  toFun w := w + v
  invFun w := w - v
  left_inv w := by simp
  right_inv w := by simp

/-- Each alternative outside W⊥ survives exactly half of the available rows. -/
theorem uniform_row_survival_half (W : Submodule (ZMod 2) (ι → ZMod 2))
    (y : ι → ZMod 2) (hy : y ∉ orthogonal W) :
    (∑ w : W, uniformRowWeight W w * (if dotProduct (w : ι → ZMod 2) y = 0 then (1 : ℝ) else 0)) =
      1 / 2 := by
  have hex : ∃ w : W, dotProduct (w : ι → ZMod 2) y ≠ 0 := by
    by_contra! h
    apply hy
    intro w hw
    exact h ⟨w, hw⟩
  obtain ⟨v, hv⟩ := hex
  have hv1 : dotProduct (v : ι → ZMod 2) y = 1 := (binaryScalar_cases _).resolve_left hv
  let f : W → ℝ := fun w => if dotProduct (w : ι → ZMod 2) y = 0 then 1 else 0
  have hflip (w : W) : f ((translateRow W v) w) = 1 - f w := by
    change (if dotProduct ((w : ι → ZMod 2) + (v : ι → ZMod 2)) y = 0 then (1 : ℝ) else 0) = _
    rw [add_dotProduct, hv1]
    rcases binaryScalar_cases (dotProduct (w : ι → ZMod 2) y) with h | h
    · norm_num [f, h]
    · norm_num [f, h]
      rfl
  have hsum := (translateRow W v).sum_comp f
  simp_rw [hflip] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  have hcard : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (Fintype.card W : ℝ) - ∑ w, f w = ∑ w, f w at hsum
  change (∑ w, (Fintype.card W : ℝ)⁻¹ * f w) = _
  rw [← Finset.mul_sum]
  field_simp
  linarith

/-- Fewer than 2^b forbidden alternatives can all be excluded by b available rows.
This is a finite product-space existence proof, with the exact half-row counts. -/
theorem exists_rows_avoiding (W : Submodule (ZMod 2) (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) (hS : ∀ y ∈ S, y ∉ orthogonal W)
    (b : ℕ) (hcard : S.card < 2 ^ b) :
    ∃ rows : Fin b → W, ∀ y ∈ S, ∃ j, dotProduct (rows j : ι → ZMod 2) y ≠ 0 := by
  let f := fun (y : ι → ZMod 2) (w : W) =>
    if dotProduct (w : ι → ZMod 2) y = 0 then (1 : ℝ) else 0
  let survivors := fun rows : Fin b → W => ∑ y ∈ S, ∏ j, f y (rows j)
  have hmean : expect (uniformRowWeight W) survivors = (S.card : ℝ) * (1 / 2 : ℝ) ^ b := by
    calc
      _ = ∑ y ∈ S, expect (uniformRowWeight W) (fun rows : Fin b → W => ∏ j, f y (rows j)) := by
        simp only [survivors, expect, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ _y ∈ S, (1 / 2 : ℝ) ^ b := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [expect_product, uniform_row_survival_half W y (hS y hy)]
      _ = _ := by simp
  have hstrict : (S.card : ℝ) * (1 / 2 : ℝ) ^ b < 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (div_lt_one (pow_pos (by norm_num : (0 : ℝ) < 2) b)).mpr
    exact_mod_cast hcard
  by_contra! hbad
  have hpoint (rows : Fin b → W) : (1 : ℝ) ≤ survivors rows := by
    obtain ⟨y, hy, hall⟩ := hbad rows
    have hyone : (∏ j : Fin b, f y (rows j)) = 1 := by simp [f, hall]
    change (1 : ℝ) ≤ ∑ u ∈ S, ∏ j : Fin b, f u (rows j)
    rw [← hyone]
    apply Finset.single_le_sum _ hy
    intro u hu
    apply Finset.prod_nonneg
    intro j hj
    dsimp [f]
    split_ifs <;> norm_num
  have h := expect_mono (uniformRowWeight_nonneg W) hpoint
  rw [expect_const (uniformRowWeight_sum W), hmean] at h
  linarith

theorem exists_subspace_avoiding (W : Submodule (ZMod 2) (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) (hS : ∀ y ∈ S, y ∉ orthogonal W)
    (b : ℕ) (hcard : S.card < 2 ^ b) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2), V ≤ W ∧ Module.finrank (ZMod 2) V ≤ b ∧
      ∀ y ∈ S, y ∉ orthogonal V := by
  obtain ⟨rows, hrows⟩ := exists_rows_avoiding W S hS b hcard
  let V := Submodule.span (ZMod 2) (Set.range (fun j => (rows j : ι → ZMod 2)))
  refine ⟨V, ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro w ⟨j, rfl⟩
    exact (rows j).property
  · have h := finrank_span_le_card (R := ZMod 2) (Set.range (fun j => (rows j : ι → ZMod 2)))
    have hc := Fintype.card_range_le (fun j => (rows j : ι → ZMod 2))
    rw [Set.toFinset_card] at h
    exact h.trans (by simpa only [Fintype.card_fin] using hc)
  · intro y hy horth
    obtain ⟨j, hj⟩ := hrows y hy
    exact hj (horth _ (Submodule.subset_span ⟨j, rfl⟩))

theorem binarySupport_injective : Function.Injective (binarySupport (ι := ι)) := by
  intro x y h
  ext i
  have hm : x i ≠ 0 ↔ y i ≠ 0 := by
    have hh := congrArg (fun s : Finset ι => i ∈ s) h
    exact Eq.to_iff (by simpa only [binarySupport, Finset.mem_filter, Finset.mem_univ, true_and] using hh)
  rcases binaryScalar_cases (x i) with hx | hx <;>
    rcases binaryScalar_cases (y i) with hy | hy <;> simp_all

/-- The forbidden set S in equation K.5. -/
def shortResidualWords (W : Submodule (ZMod 2) (ι → ZMod 2)) (D : ℕ) : Finset (ι → ZMod 2) :=
  Finset.univ.filter (fun y => y ∉ orthogonal W ∧ 1 ≤ (binarySupport y).card ∧ (binarySupport y).card ≤ D)

theorem zero_not_shortResidualWords (W : Submodule (ZMod 2) (ι → ZMod 2)) (D : ℕ) :
    (0 : ι → ZMod 2) ∉ shortResidualWords W D := by
  simp [shortResidualWords, binarySupport]

/-- The first counting inequality in K.6, including the zero support. -/
theorem shortResidualWords_card_add_one_le_choose
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (D : ℕ) :
    (shortResidualWords W D).card + 1 ≤ ∑ j ∈ Finset.range (D + 1), (Fintype.card ι).choose j := by
  let S := shortResidualWords W D
  let B := (Finset.range (D + 1)).biUnion (fun j => (Finset.univ : Finset ι).powersetCard j)
  have hcard : ((insert (0 : ι → ZMod 2) S).image binarySupport).card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ binarySupport_injective,
      Finset.card_insert_of_notMem (zero_not_shortResidualWords W D)]
  have hsub : (insert (0 : ι → ZMod 2) S).image binarySupport ⊆ B := by
    intro I hI
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hI
    have hsize : (binarySupport y).card ≤ D := by
      rcases Finset.mem_insert.mp hy with hzero | hy
      · subst y
        simp [binarySupport]
      · exact (Finset.mem_filter.mp hy).2.2.2
    apply Finset.mem_biUnion.mpr
    refine ⟨(binarySupport y).card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  calc
    _ = ((insert (0 : ι → ZMod 2) S).image binarySupport).card := hcard.symm
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ _ := by
      have hB : B.card ≤ ∑ j ∈ Finset.range (D + 1),
          ((Finset.univ : Finset ι).powersetCard j).card := Finset.card_biUnion_le
      simpa only [Finset.card_powersetCard, Finset.card_univ] using
        hB

/-- The elementary sum-of-powers bound displayed in K.6. -/
theorem sum_powers_le_succ_pow (r D : ℕ) :
    (∑ j ∈ Finset.range (D + 1), r ^ j) ≤ (r + 1) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have hp : r ^ D ≤ (r + 1) ^ D := Nat.pow_le_pow_left (by omega) D
    rw [pow_succ, pow_succ]
    nlinarith

/-- All of the cardinality chain needed for the rank bound K.6. -/
theorem shortResidualWords_card_lt_pow (W : Submodule (ZMod 2) (ι → ZMod 2))
    (D ell : ℕ) (hell : Fintype.card ι + 1 ≤ 2 ^ ell) :
    (shortResidualWords W D).card < 2 ^ (D * ell) := by
  have hchoose : (∑ j ∈ Finset.range (D + 1), (Fintype.card ι).choose j) ≤
      ∑ j ∈ Finset.range (D + 1), (Fintype.card ι) ^ j :=
    Finset.sum_le_sum (fun j _ => Nat.choose_le_pow _ _)
  have hpow : (Fintype.card ι + 1) ^ D ≤ 2 ^ (D * ell) := by
    simpa only [← pow_mul, Nat.mul_comm] using Nat.pow_le_pow_left hell D
  have h := (shortResidualWords_card_add_one_le_choose W D).trans
    (hchoose.trans ((sum_powers_le_succ_pow _ D).trans hpow))
  omega

/-- The selected row span lies in W, has at most D*ell dimensions, and leaves
only residual-kernel words or words with support at least D+1. -/
theorem exists_small_check_space (W : Submodule (ZMod 2) (ι → ZMod 2))
    (D ell : ℕ) (hell : Fintype.card ι + 1 ≤ 2 ^ ell) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2), V ≤ W ∧ Module.finrank (ZMod 2) V ≤ D * ell ∧
      ∀ y ∈ orthogonal V, y ∉ orthogonal W → D + 1 ≤ (binarySupport y).card := by
  obtain ⟨V, hVW, hdim, hkill⟩ := exists_subspace_avoiding W (shortResidualWords W D)
    (fun y hy => (Finset.mem_filter.mp hy).2.1) (D * ell) (shortResidualWords_card_lt_pow W D ell hell)
  refine ⟨V, hVW, hdim, ?_⟩
  intro y hy hnot
  by_contra hsize
  have hnonzero : y ≠ 0 := by rintro rfl; exact hnot (orthogonal W).zero_mem
  have hsupport : 1 ≤ (binarySupport y).card := by
    apply Finset.card_pos.mpr
    by_contra hempty
    have he : binarySupport y = binarySupport (0 : ι → ZMod 2) := by
      simpa [binarySupport] using Finset.not_nonempty_iff_eq_empty.mp hempty
    exact hnonzero (binarySupport_injective he)
  exact hkill y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hsupport, by omega⟩) hy

end
end ResidualChecks
end PaperMath
