module

public import PaperMath.Common.PowerChecks
public import PaperMath.Common.GeometricBasicBounds
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

section LinearChecks
variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
variable {r : ℕ}

omit [CharP K 2] in
theorem algebraMap_binary_coefficient (b : ZMod 2) :
    algebraMap (ZMod 2) K b = if b = 0 then 0 else 1 := by
  fin_cases b
  · change algebraMap (ZMod 2) K (0 : ZMod 2) = if (0 : ZMod 2) = 0 then 0 else 1
    rw [map_zero, ite_eq_left rfl]
  · change algebraMap (ZMod 2) K (1 : ZMod 2) = if (1 : ZMod 2) = 0 then 0 else 1
    rw [map_one, ite_eq_right one_ne_zero]

/-- G.6 as a binary linear map into t field coordinates. -/
def powerCheckLinearMap (a : Fin r → K) (t : ℕ) :
    (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin t → K) where
  toFun x l := ∑ i, algebraMap (ZMod 2) K (x i) * a i ^ (2 * l.val + 1)
  map_add' x y := by
    ext l
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' b x := by
    ext l
    simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]

omit [CharP K 2] in
theorem powerCheckLinearMap_apply (a : Fin r → K) (t : ℕ)
    (x : Fin r → ZMod 2) (l : Fin t) :
    powerCheckLinearMap a t x l = binaryPowerCheck a x l.val := by
  simp [powerCheckLinearMap, binaryPowerCheck, algebraMap_binary_coefficient]

omit [CharP K 2] in
theorem powerCheckLinearMap_ker (a : Fin r → K) (t : ℕ) :
    (LinearMap.ker (powerCheckLinearMap a t) : Set (Fin r → ZMod 2)) = powerCheckCode a t := by
  ext x
  constructor
  · intro hx l hl
    have h := congrFun hx (⟨l, hl⟩ : Fin t)
    simpa [powerCheckLinearMap_apply] using h
  · intro hx
    apply funext
    intro l
    simpa [powerCheckLinearMap_apply] using hx l.val l.isLt

omit [CharP K 2] in
/-- A field-valued t-check map has binary codimension at most t times
the binary field dimension. This is the rank bound in G.6. -/
theorem powerCheck_codimension_le [FiniteDimensional (ZMod 2) K]
    (a : Fin r → K) (t : ℕ) :
    Module.finrank (ZMod 2) (orthogonal (LinearMap.ker (powerCheckLinearMap a t))) ≤
      t * Module.finrank (ZMod 2) K := by
  let f := powerCheckLinearMap a t
  have ho := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := coordinatePairing (K := ZMod 2) (ι := Fin r)) (LinearMap.ker f)
  rw [coordinatePairing_nondegenerate.ker_eq_bot, inf_bot_eq] at ho
  have hd : Module.finrank (ZMod 2) (LinearMap.ker f) +
      Module.finrank (ZMod 2) (orthogonal (LinearMap.ker f)) = r := by
    simp at ho
    convert ho using 2; congr 1
  have hrank := f.finrank_range_add_finrank_ker
  have hle := (LinearMap.range f).finrank_le
  have hcod : Module.finrank (ZMod 2) (Fin t → K) = t * Module.finrank (ZMod 2) K := by
    simp [Module.finrank_pi_fintype]
  rw [hcod] at hle
  have hrank' : Module.finrank (ZMod 2) (LinearMap.range f) +
      Module.finrank (ZMod 2) (LinearMap.ker f) = r := by simpa using hrank
  change Module.finrank (ZMod 2) (orthogonal (LinearMap.ker f)) ≤ _
  omega

theorem geometricG_le_powerChecks [FiniteDimensional (ZMod 2) K]
    (a : Fin r → K) (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (t : ℕ) :
    geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      (t * Module.finrank (ZMod 2) K : ℕ) + (r : ℝ) / (2 * t + 1 : ℕ) := by
  let f := powerCheckLinearMap a t
  have hG := geometricG_le (W := ⊤) (V := orthogonal (LinearMap.ker f)) le_top
  rw [linearObjective, orthogonal_orthogonal] at hG
  have hdim : (Module.finrank (ZMod 2) (orthogonal (LinearMap.ker f)) : ℝ) ≤
      (t * Module.finrank (ZMod 2) K : ℕ) := by
    exact_mod_cast powerCheck_codimension_le a t
  have htau : tau 0 (LinearMap.ker f : Set (Fin r → ZMod 2)) ≤
      (r : ℝ) / (2 * t + 1 : ℕ) := by
    rw [powerCheckLinearMap_ker]
    simpa using tau_powerCheckCode_le a ha hne t
  linarith

end LinearChecks

section Points
variable {K : Type*} [Field K] [Fintype K]

theorem exists_distinct_nonzero_points (r : ℕ) (hr : r + 1 ≤ Fintype.card K) :
    ∃ a : Fin r → K, Function.Injective a ∧ ∀ i, a i ≠ 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (r + 1)) (β := K) (by simpa using hr)
  refine ⟨fun i => e i.succ - e 0, ?_, ?_⟩
  · intro i j hij
    exact Fin.succ_injective _ (e.injective (sub_left_inj.mp hij))
  · intro i
    exact sub_ne_zero.mpr fun h => Fin.succ_ne_zero i (e.injective h)

end Points

/-- Equation G.7 with the exact integer ceiling logarithm, including r=0.
The field, evaluation points, and rank bound are all constructed in this proof. -/
theorem geometricG_top_le_powerChecks (r t : ℕ) :
    geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      (t * Nat.clog 2 (r + 1) : ℕ) + (r : ℝ) / (2 * t + 1 : ℕ) := by
  by_cases hr : r = 0
  · subst r
    simpa using geometricG_le_card (⊤ : Submodule (ZMod 2) (Fin 0 → ZMod 2))
  let l := Nat.clog 2 (r + 1)
  have hl : l ≠ 0 := (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < r + 1)).ne'
  let K := GaloisField 2 l
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l hl
  obtain ⟨a, ha, hne⟩ := exists_distinct_nonzero_points (K := K) r (by
    rw [hcard]
    exact Nat.le_pow_clog (by decide) _)
  have hg := geometricG_le_powerChecks a ha hne t
  have hdim : Module.finrank (ZMod 2) K = l := GaloisField.finrank 2 hl
  rw [hdim] at hg
  exact hg

theorem geometricG_top_le_powerChecks_realCeil (r t : ℕ) :
    geometricG (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      (t * ⌈Real.logb 2 (r + 1 : ℕ)⌉₊ : ℕ) + (r : ℝ) / (2 * t + 1 : ℕ) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.natCeil_logb_natCast]
  exact geometricG_top_le_powerChecks r t

end
end PaperMath
