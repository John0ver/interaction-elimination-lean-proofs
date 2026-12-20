module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Lean.Elab.Tactic.Omega

/-!
# Ordered blocks and the knowledge filtration

Source: final PDF, physical pages 5-6 and 18, equation (2.3) and Lemma A.1.
`stage i` assigns a coordinate to its ordered block. `prefixKnowledge E stage t`
is the part of the row space supported in blocks strictly before `t`.
The algebraic facts are proved over any field, hence apply to the paper's F₂.
-/

@[expose] public section

namespace PaperMath

abbrev BinaryWord (r : ℕ) := Fin r → ZMod 2

variable {K ι : Type*} [Field K] {m : ℕ}

/-- Rows supported on blocks with index strictly below `t`. -/
def prefixSupport (stage : ι → Fin m) (t : ℕ) : Submodule K (ι → K) where
  carrier := {v | ∀ i, t ≤ (stage i).val → v i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c v hv i hi
    change c * v i = 0
    rw [hv i hi, mul_zero]

/-- The paper's `U_j`, with `t` the number of completed blocks. -/
def prefixKnowledge (E : Submodule K (ι → K)) (stage : ι → Fin m) (t : ℕ) :
    Submodule K (ι → K) := E ⊓ prefixSupport stage t

/-- Restriction of a row to one current block. -/
def currentRestriction (stage : ι → Fin m) (j : ℕ) :
    (ι → K) →ₗ[K] ({i // (stage i).val = j} → K) where
  toFun v i := v i.val
  map_add' := by intro a b; rfl
  map_smul' := by intro c v; rfl

/-- The current knowledge space `W_j` from equation (2.3). -/
def stageKnowledge (E : Submodule K (ι → K)) (stage : ι → Fin m) (j : ℕ) :
    Submodule K ({i // (stage i).val = j} → K) :=
  (prefixKnowledge E stage (j + 1)).map (currentRestriction stage j)

theorem prefixSupport_mono (stage : ι → Fin m) {s t : ℕ} (h : s ≤ t) :
    prefixSupport (K := K) stage s ≤ prefixSupport stage t := by
  intro v hv i hi
  exact hv i (h.trans hi)

theorem prefixKnowledge_mono (E : Submodule K (ι → K)) (stage : ι → Fin m)
    {s t : ℕ} (h : s ≤ t) :
    prefixKnowledge E stage s ≤ prefixKnowledge E stage t := by
  intro v hv
  exact ⟨hv.1, prefixSupport_mono stage h hv.2⟩

@[simp] theorem prefixKnowledge_zero (E : Submodule K (ι → K)) (stage : ι → Fin m) :
    prefixKnowledge E stage 0 = ⊥ := by
  apply le_antisymm
  · intro v hv
    have hzero : v = 0 := by
      funext i
      exact hv.2 i (Nat.zero_le _)
    simpa only [hzero] using (Submodule.zero_mem (⊥ : Submodule K (ι → K)))
  · exact bot_le

@[simp] theorem prefixKnowledge_end (E : Submodule K (ι → K)) (stage : ι → Fin m) :
    prefixKnowledge E stage m = E := by
  apply le_antisymm inf_le_left
  intro v hv
  refine ⟨hv, ?_⟩
  intro i hi
  exact False.elim ((Nat.not_le_of_lt (stage i).isLt) hi)

/-- A.1's first proof step: the current restriction has precisely the preceding
knowledge space as its kernel, after inclusion back into the ambient row space. -/
theorem currentRestriction_kernel (E : Submodule K (ι → K))
    (stage : ι → Fin m) (j : ℕ) :
    (LinearMap.ker ((currentRestriction (K := K) stage j).domRestrict
      (prefixKnowledge E stage (j + 1)))).map
        (prefixKnowledge E stage (j + 1)).subtype =
      prefixKnowledge E stage j := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.property.1, ?_⟩
    intro i hi
    by_cases hij : (stage i).val = j
    · change currentRestriction stage j w.val = 0 at hw
      have h := congrFun hw ⟨i, hij⟩
      exact h
    · exact w.property.2 i (by omega)
  · intro hv
    have hnext : v ∈ prefixKnowledge E stage (j + 1) :=
      prefixKnowledge_mono E stage (Nat.le_succ _) hv
    refine ⟨⟨v, hnext⟩, ?_, rfl⟩
    change currentRestriction stage j v = 0
    funext i
    exact hv.2 i (by rw [i.property])

/-- The dimension gained at a stage is exactly the dimension of its current
restriction. This is the rank-nullity step in the proof of (A.1). -/
theorem stageKnowledge_finrank_step [Fintype ι] (E : Submodule K (ι → K))
    (stage : ι → Fin m) (j : ℕ) :
    Module.finrank K (stageKnowledge E stage j) +
      Module.finrank K (prefixKnowledge E stage j) =
        Module.finrank K (prefixKnowledge E stage (j + 1)) := by
  classical
  let f := (currentRestriction (K := K) stage j).domRestrict
    (prefixKnowledge E stage (j + 1))
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have hk : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (prefixKnowledge E stage j) := by
    rw [← currentRestriction_kernel E stage j, Submodule.finrank_map_subtype_eq]
  have hRange : LinearMap.range f = stageKnowledge E stage j := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  rw [hk, hRange] at hr
  exact hr

/-- Equation (A.1), expressed for the row subspace `E`: all current knowledge
increments sum to the dimension of the full row space. -/
theorem stageKnowledge_finrank_sum [Fintype ι] (E : Submodule K (ι → K))
    (stage : ι → Fin m) :
    (∑ j ∈ Finset.range m, Module.finrank K (stageKnowledge E stage j)) =
      Module.finrank K E := by
  have hsum : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, Module.finrank K (stageKnowledge E stage j)) =
        Module.finrank K (prefixKnowledge E stage n) := by
    intro n
    induction n with
    | zero =>
      rw [prefixKnowledge_zero (K := K) E stage]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_comm]
      exact stageKnowledge_finrank_step E stage n
  have h := hsum m
  rw [prefixKnowledge_end (K := K) E stage] at h
  exact h

end PaperMath
