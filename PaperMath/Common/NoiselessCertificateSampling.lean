module

public import PaperMath.Common.NoiselessQueryTree
public import PaperMath.Common.FractionalMaskSampling
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace PaperMath
namespace NoiselessVerification
noncomputable section
open scoped Classical
variable {ι : Type*}

/-- Read the whole fixed list and remember whether every exact response so far
matches. Even a mismatch changes no later query coordinate. -/
def verifyAll (z : ι → ZMod 2) (ok : Bool) : List ι → QueryTree ι
  | [] => .leaf ok
  | i :: is => .query i (fun b => verifyAll z (ok && decide (b = z i)) is)

theorem verifyAll_accept_iff (z x : ι → ZMod 2) (ok : Bool) (l : List ι) :
    (verifyAll z ok l).run x = true ↔ ok = true ∧ ∀ i ∈ l, x i = z i := by
  induction l generalizing ok with
  | nil => simp [verifyAll, QueryTree.run]
  | cons i is ih => simp [verifyAll, QueryTree.run, ih, and_assoc]

theorem verifyAll_reads (z x : ι → ZMod 2) (ok : Bool) (l : List ι) :
    (verifyAll z ok l).reads x = l := by
  induction l generalizing ok with
  | nil => rfl
  | cons i is ih => simp [verifyAll, QueryTree.reads, ih]

/-- The source's nonadaptive exact-query verifier: its list is chosen before
any observation, and neither hidden truth nor responses can change that list. -/
def verifyList (z : ι → ZMod 2) (l : List ι) : QueryTree ι := verifyAll z true l

theorem verifyList_accept_iff (z x : ι → ZMod 2) (l : List ι) :
    (verifyList z l).run x = true ↔ ∀ i ∈ l, x i = z i := by
  simpa only [verifyList, true_and] using verifyAll_accept_iff z x true l

theorem verifyList_root_reads (z : ι → ZMod 2) (l : List ι) :
    (verifyList z l).reads z = l := by
  exact verifyAll_reads z z true l

theorem verifyList_calls_le (z x : ι → ZMod 2) (l : List ι) :
    (verifyList z l).calls x ≤ l.length := by
  simp only [verifyList, QueryTree.calls, verifyAll_reads, le_refl]

variable [Fintype ι]

/-- A sampled mask selects exact-coordinate queries before the observations. -/
def maskTree (z : ι → ZMod 2) (mask : ι → Bool) : QueryTree ι :=
  verifyList z (FractionalMask.selected mask).toList

theorem maskTree_reads (z x : ι → ZMod 2) (mask : ι → Bool) :
    (maskTree z mask).reads x = (FractionalMask.selected mask).toList :=
  verifyAll_reads z x true _

def QueryTree.Nonadaptive (t : QueryTree ι) : Prop :=
  ∀ x y : ι → ZMod 2, t.reads x = t.reads y

theorem maskTree_nonadaptive (z : ι → ZMod 2) (mask : ι → Bool) :
    (maskTree z mask).Nonadaptive := by
  intro x y
  rw [maskTree_reads, maskTree_reads]

theorem maskTree_accept_iff (z x : ι → ZMod 2) (mask : ι → Bool) :
    (maskTree z mask).run x = true ↔
      Disjoint (FractionalMask.selected mask) (differingCoordinates z x) := by
  rw [maskTree, verifyList_accept_iff, Finset.disjoint_left]
  constructor
  · intro h i hi hd
    have he := h i (by simpa using hi)
    have hne : z i ≠ x i := by simpa [differingCoordinates] using hd
    exact hne he.symm
  · intro h i hi
    by_contra he
    exact h (by simpa using hi) (by simp [differingCoordinates, Ne.symm he])

theorem maskTree_root_calls (z : ι → ZMod 2) (mask : ι → Bool) :
    (maskTree z mask).calls z = (FractionalMask.selected mask).card := by
  simp [maskTree, QueryTree.calls, verifyList_root_reads]

theorem maskTree_calls_le (z x : ι → ZMod 2) (mask : ι → Bool) :
    (maskTree z mask).calls x ≤ (FractionalMask.selected mask).card := by
  simpa only [maskTree, Finset.length_toList] using
    verifyList_calls_le z x (FractionalMask.selected mask).toList

theorem maskTree_calls_cap (z x : ι → ZMod 2) (mask : ι → Bool) :
    (maskTree z mask).calls x ≤ Fintype.card ι :=
  (maskTree_calls_le z x mask).trans (Finset.card_le_univ _)

theorem maskTree_complete (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (z : ι → ZMod 2) : acceptMass (FractionalMask.law a) (maskTree z) z = 1 := by
  have ht (mask : ι → Bool) : (maskTree z mask).run z = true :=
    (verifyList_accept_iff z z _).mpr (fun _ _ => rfl)
  simpa only [acceptMass, ht, ite_true, mul_one] using FractionalMask.law_sum a ha ha'

theorem maskTree_false_accept_le (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (z x : ι → ZMod 2) :
    acceptMass (FractionalMask.law a) (maskTree z) x ≤
      Real.exp (-(∑ i ∈ differingCoordinates z x, a i)) := by
  have h := FractionalMask.miss_le a ha ha' (differingCoordinates z x)
  convert h using 1
  apply Finset.sum_congr rfl
  intro mask _
  congr 1
  exact if_congr (maskTree_accept_iff z x mask) rfl rfl

theorem maskTree_expected_calls_le (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (z x : ι → ZMod 2) : expectedCalls (FractionalMask.law a) (maskTree z) x ≤ ∑ i, a i := by
  calc
    _ ≤ ∑ mask, FractionalMask.law a mask * ((FractionalMask.selected mask).card : ℝ) := by
      apply Finset.sum_le_sum
      intro mask _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast maskTree_calls_le z x mask)
        (FractionalMask.law_nonneg a ha ha' mask)
    _ = _ := FractionalMask.expected_count a ha ha'

theorem maskTree_expected_root_calls (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i ≤ 1) (z : ι → ZMod 2) :
    expectedCalls (FractionalMask.law a) (maskTree z) z = ∑ i, a i := by
  simpa only [expectedCalls, maskTree_root_calls] using FractionalMask.expected_count a ha ha'

theorem exp_neg_one_lt_half : Real.exp (-1) < (1 : ℝ) / 2 := by
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two

end
end NoiselessVerification
end PaperMath
