module

public import PaperMath.Common.FiniteConditionalEntropy
public import PaperMath.Common.Knowledge
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace PaperMath
namespace FiniteConditioning
noncomputable section
open scoped Classical

theorem sum_fin_differences (u : ℕ → ℝ) (m : ℕ) :
    (∑ j : Fin m, (u (j.val + 1) - u j.val)) = u m - u 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- A finite entropy chain for any sequence of actual refining statistics.
Each next statistic has exactly the same fibers as current statistic plus block.
No independence between the blocks, before or after conditioning, is required. -/
theorem entropy_chain {Ω α : Type*} [Fintype Ω] [Fintype α]
    {m : ℕ} {β : Fin m → Type*} [∀ j, Fintype (β j)]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : ℕ → Ω → α) (g : ∀ j, Ω → β j)
    (hf : ∀ j : Fin m, ∀ ω z,
      f (j.val + 1) ω = f (j.val + 1) z ↔ f j.val ω = f j.val z ∧ g j ω = g j z) :
    (∑ j : Fin m, ∑ a, marginal p (f j.val) a *
      finiteEntropy (conditional p (f j.val) (g j) a)) =
      finiteEntropy (marginal p (f m)) - finiteEntropy (marginal p (f 0)) := by
  have hstep (j : Fin m) :
      (∑ a, marginal p (f j.val) a * finiteEntropy (conditional p (f j.val) (g j) a)) =
        finiteEntropy (marginal p (f (j.val + 1))) - finiteEntropy (marginal p (f j.val)) := by
    rw [conditional_entropy_identity hp]
    congr 1
    apply entropy_eq_of_fibers
    intro ω z
    simpa only [Prod.mk.injEq] using (hf j ω z).symm
  simp_rw [hstep]
  exact sum_fin_differences (fun j => finiteEntropy (marginal p (f j))) m

variable {ι σ : Type*} {m : ℕ}

/-- Exact given signature and past coordinates, with fixed zeros outside the
past. Its values contain neither current nor future coordinates. -/
def prefixView (stage : ι → Fin m) (t : ℕ) (u : (ι → ZMod 2) × σ) : σ × (ι → ZMod 2) :=
  (u.2, fun i => if (stage i).val < t then u.1 i else 0)

theorem prefixView_fibers (stage : ι → Fin m) (t : ℕ) (u v : (ι → ZMod 2) × σ) :
    prefixView stage t u = prefixView stage t v ↔
      u.2 = v.2 ∧ ∀ i, (stage i).val < t → u.1 i = v.1 i := by
  simp only [prefixView, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hx⟩
    refine ⟨hs, ?_⟩
    intro i hi
    simpa only [hi, ite_true] using congrFun hx i
  · rintro ⟨hs, hx⟩
    refine ⟨hs, funext ?_⟩
    intro i
    by_cases hi : (stage i).val < t
    · simp only [hi, ite_true, hx i hi]
    · simp only [hi, ite_false]

theorem prefixView_successor_fibers (stage : ι → Fin m) (j : Fin m)
    (u v : (ι → ZMod 2) × σ) :
    prefixView stage (j.val + 1) u = prefixView stage (j.val + 1) v ↔
      prefixView stage j.val u = prefixView stage j.val v ∧
        currentRestriction stage j.val u.1 = currentRestriction stage j.val v.1 := by
  rw [prefixView_fibers, prefixView_fibers]
  constructor
  · rintro ⟨hs, hx⟩
    refine ⟨⟨hs, fun i hi => hx i (by omega)⟩, ?_⟩
    funext i
    exact hx i.val (by have := i.property; omega)
  · rintro ⟨⟨hs, hpast⟩, hcurrent⟩
    refine ⟨hs, ?_⟩
    intro i hi
    by_cases hlt : (stage i).val < j.val
    · exact hpast i hlt
    · have he : (stage i).val = j.val := by omega
      exact congrFun hcurrent ⟨i, he⟩

theorem prefixView_zero_fibers (stage : ι → Fin m) (u v : (ι → ZMod 2) × σ) :
    prefixView stage 0 u = prefixView stage 0 v ↔ u.2 = v.2 := by
  simp [prefixView_fibers]

theorem prefixView_end_fibers (stage : ι → Fin m) (u v : (ι → ZMod 2) × σ) :
    prefixView stage m u = prefixView stage m v ↔ u = v := by
  rw [prefixView_fibers]
  constructor
  · rintro ⟨hs, hx⟩
    exact Prod.ext (funext (fun i => hx i (stage i).isLt)) hs
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩

variable [Fintype ι] [Fintype σ]
local instance (stage : ι → Fin m) (j : Fin m) :
    DecidableEq {i // (stage i).val = j.val} := Classical.decEq _

/-- The exact conditional block entropy chain in M.3, for the original ordered
coordinate partition and actual signature random variable. -/
theorem block_entropy_chain (stage : ι → Fin m) (p : ((ι → ZMod 2) × σ) → ℝ)
    (hp : ∀ u, 0 ≤ p u) :
    (∑ j : Fin m, ∑ a, marginal p (prefixView stage j.val) a *
      finiteEntropy (conditional p (prefixView stage j.val)
        (fun u => currentRestriction stage j.val u.1) a)) =
      finiteEntropy p - finiteEntropy (marginal p Prod.snd) := by
  have h := entropy_chain hp (prefixView stage)
    (fun j u => currentRestriction stage j.val u.1) (prefixView_successor_fibers stage)
  have h0 : finiteEntropy (marginal p (prefixView stage 0)) =
      finiteEntropy (marginal p Prod.snd) :=
    entropy_eq_of_fibers p _ _ (prefixView_zero_fibers stage)
  have hm : finiteEntropy (marginal p (prefixView stage m)) = finiteEntropy p := by
    have hi := entropy_eq_of_fibers p (prefixView stage m) id (prefixView_end_fibers stage)
    have hid : marginal p id = p := by
      funext u
      unfold marginal
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv
        simp [hv]
      · simp
    simpa only [hid] using hi
  rw [h0, hm] at h
  exact h

end
end FiniteConditioning
end PaperMath
