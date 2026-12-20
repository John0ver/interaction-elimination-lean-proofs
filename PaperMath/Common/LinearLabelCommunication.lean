module

public import PaperMath.Common.PrefixCommunication
public import PaperMath.Appendix.A1Matrix
public import Mathlib.FieldTheory.Finiteness

/-! Uniform actual matrix labels and successful variable-length leaves in E.4.
Private abandonment is allowed to depend on the entire world; only completed
leaves are required to determine the prescribed value Sx. -/
@[expose] public section
namespace PaperMath.LinearLabelCommunication
noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι]
local instance : DecidableEq (ι → ZMod 2) := Classical.decEq _

def fiberEquivKernel (S : Matrix κ ι (ZMod 2)) (z : ι → ZMod 2) :
    {x // S.mulVec x = S.mulVec z} ≃ LinearMap.ker S.mulVecLin where
  toFun x := ⟨x.val - z, by change S.mulVec (x.val - z) = 0; rw [Matrix.mulVec_sub, x.property, sub_self]⟩
  invFun v := ⟨v.val + z, by rw [Matrix.mulVec_add, show S.mulVec v.val = 0 from v.property, zero_add]⟩
  left_inv x := by ext; exact sub_add_cancel _ _
  right_inv v := by ext; exact add_sub_cancel_right _ _

/-- Every attainable value of Sx has exactly the same number of worlds. -/
theorem fiber_card (S : Matrix κ ι (ZMod 2)) (z : ι → ZMod 2) :
    Fintype.card {x // S.mulVec x = S.mulVec z} =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker S.mulVecLin) := by
  rw [Fintype.card_congr (fiberEquivKernel S z), Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- Uniform X induces the exact mass 2^(-rank S) on each attainable label. -/
theorem uniform_fiber_mass (S : Matrix κ ι (ZMod 2)) (z : ι → ZMod 2) :
    (Fintype.card {x // S.mulVec x = S.mulVec z} : ℝ) /
      (Fintype.card (ι → ZMod 2) : ℝ) = (1 / 2 : ℝ) ^ S.rank := by
  have hr : S.rank + Module.finrank (ZMod 2) (LinearMap.ker S.mulVecLin) = Fintype.card ι := by
    simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card] using S.mulVecLin.finrank_range_add_finrank_ker
  rw [fiber_card, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [← hr, pow_add]
  field_simp
  rw [← mul_pow]
  norm_num

def leafMass (emit : (ι → ZMod 2) → Option (List Bool)) (word : List Bool) : ℝ :=
  (Fintype.card {x // emit x = some word} : ℝ) / Fintype.card (ι → ZMod 2)

theorem leafMass_nonneg (emit : (ι → ZMod 2) → Option (List Bool)) (word : List Bool) :
    0 ≤ leafMass emit word := by unfold leafMass; positivity

/-- Recoverability of Sx on each completed leaf gives its mass bound;
abandoned worlds impose no restriction on the encoding function. -/
theorem leafMass_le (S : Matrix κ ι (ZMod 2))
    (emit : (ι → ZMod 2) → Option (List Bool))
    (decode : List Bool → (κ → ZMod 2))
    (hdecode : ∀ x word, emit x = some word → decode word = S.mulVec x)
    (word : List Bool) : leafMass emit word ≤ (1 / 2 : ℝ) ^ S.rank := by
  by_cases h : ∃ z, emit z = some word
  · obtain ⟨z, hz⟩ := h
    have hinj : Function.Injective (fun x : {x // emit x = some word} =>
        (⟨x.val, (hdecode x.val word x.property).symm.trans (hdecode z word hz)⟩ :
          {x // S.mulVec x = S.mulVec z})) := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun q : {x // S.mulVec x = S.mulVec z} => q.val) hxy)
    have hc := Fintype.card_le_of_injective _ hinj
    calc
      leafMass emit word ≤ (Fintype.card {x // S.mulVec x = S.mulVec z} : ℝ) /
          (Fintype.card (ι → ZMod 2) : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast hc
      _ = _ := uniform_fiber_mass S z
  · have hi : IsEmpty {x // emit x = some word} := ⟨fun x => h ⟨x.val, x.property⟩⟩
    let := hi
    have hc : Fintype.card {x // emit x = some word} = 0 := Fintype.card_eq_zero_iff.mpr hi
    unfold leafMass
    rw [hc]
    norm_num only [Nat.cast_zero, zero_div]
    positivity

def completedWords (emit : (ι → ZMod 2) → Option (List Bool)) : Finset (List Bool) :=
  (Finset.univ.image emit).filterMap id (by intro a b c ha hb; cases a <;> cases b <;> simp_all)

theorem mem_completedWords (emit : (ι → ZMod 2) → Option (List Bool)) (word : List Bool) :
    word ∈ completedWords emit ↔ ∃ x, emit x = some word := by
  simp [completedWords, Finset.mem_filterMap, Finset.mem_image]

theorem leafMass_sum (emit : (ι → ZMod 2) → Option (List Bool)) (word : List Bool) :
    leafMass emit word = ∑ x, (if emit x = some word then (1 : ℝ) else 0) /
      (Fintype.card (ι → ZMod 2) : ℝ) := by
  rw [← Finset.sum_div]
  unfold leafMass
  congr 1
  rw [Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

def completionMass (emit : (ι → ZMod 2) → Option (List Bool)) : ℝ :=
  ∑ word : completedWords emit, leafMass emit word.val

theorem completionMass_eq (emit : (ι → ZMod 2) → Option (List Bool)) :
    completionMass emit = (∑ x, if (emit x).isSome then (1 : ℝ) else 0) /
      Fintype.card (ι → ZMod 2) := by
  unfold completionMass
  simp_rw [leafMass_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  cases he : emit x with
  | none => simp
  | some word =>
    have hm := (mem_completedWords emit word).mpr ⟨x, he⟩
    let word' : completedWords emit := ⟨word, hm⟩
    rw [Finset.sum_eq_single word']
    · simp [word']
    · intro other _ hne
      have hne' : word ≠ other.val := fun h => hne (Subtype.ext h.symm)
      simp only [Option.some.injEq, hne', ite_false, zero_div]
    · simp

theorem completionMass_bounds (emit : (ι → ZMod 2) → Option (List Bool)) :
    0 ≤ completionMass emit ∧ completionMass emit ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun word _ => leafMass_nonneg emit word.val)
  · rw [completionMass_eq]
    have hn : 0 < (Fintype.card (ι → ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ ∑ _x : ι → ZMod 2, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs <;> norm_num
      _ = _ := by simp

/-- Completed leaf code lengths are part of the actual paid bits. Costs on
abandoned paths are included and may be positive. -/
theorem completed_length_le_actual (emit : (ι → ZMod 2) → Option (List Bool))
    (cost : (ι → ZMod 2) → ℕ)
    (hcost : ∀ x word, emit x = some word → word.length ≤ cost x) :
    (∑ word : completedWords emit, leafMass emit word.val * (word.val.length : ℝ)) ≤
      (∑ x, (cost x : ℝ)) / Fintype.card (ι → ZMod 2) := by
  simp_rw [leafMass_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  cases he : emit x with
  | none => simp only [reduceCtorEq, ite_false, zero_div, zero_mul, Finset.sum_const_zero]; positivity
  | some word =>
    have hm := (mem_completedWords emit word).mpr ⟨x, he⟩
    let word' : completedWords emit := ⟨word, hm⟩
    rw [Finset.sum_eq_single word']
    · simp only [word', ite_true, one_div]
      have hlen : (word.length : ℝ) ≤ cost x := by exact_mod_cast hcost x word he
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left hlen (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (ι → ZMod 2))))
    · intro other _ hne
      have hne' : word ≠ other.val := fun h => hne (Subtype.ext h.symm)
      simp only [Option.some.injEq, hne', ite_false, zero_div, zero_mul]
    · simp

/-- The source E.4 completed-leaf term for the actual uniform-world encoder. -/
theorem completed_length_lower (S : Matrix κ ι (ZMod 2))
    (emit : (ι → ZMod 2) → Option (List Bool))
    (decode : List Bool → (κ → ZMod 2))
    (hdecode : ∀ x word, emit x = some word → decode word = S.mulVec x)
    (hprefix : InformationTheory.IsPrefixFree (completedWords emit : Set (List Bool))) :
    (∑ word : completedWords emit, leafMass emit word.val) * S.rank +
      (∑ word : completedWords emit, leafMass emit word.val) *
        Real.logb 2 (∑ word : completedWords emit, leafMass emit word.val) ≤
      ∑ word : completedWords emit, leafMass emit word.val * (word.val.length : ℝ) :=
  PrefixCommunication.prefix_length_lower _ hprefix _
    (fun word => leafMass_nonneg emit word.val) S.rank
    (fun word => leafMass_le S emit decode hdecode word.val)

theorem actual_communication_lower (S : Matrix κ ι (ZMod 2))
    (emit : (ι → ZMod 2) → Option (List Bool))
    (decode : List Bool → (κ → ZMod 2))
    (hdecode : ∀ x word, emit x = some word → decode word = S.mulVec x)
    (hprefix : InformationTheory.IsPrefixFree (completedWords emit : Set (List Bool)))
    (cost : (ι → ZMod 2) → ℕ)
    (hcost : ∀ x word, emit x = some word → word.length ≤ cost x) :
    (∑ word : completedWords emit, leafMass emit word.val) * S.rank +
      (∑ word : completedWords emit, leafMass emit word.val) *
        Real.logb 2 (∑ word : completedWords emit, leafMass emit word.val) ≤
      (∑ x, (cost x : ℝ)) / Fintype.card (ι → ZMod 2) :=
  (completed_length_lower S emit decode hdecode hprefix).trans (completed_length_le_actual emit cost hcost)

end
end PaperMath.LinearLabelCommunication
