module

public import PaperMath.Common.StageRecordLessons
public import PaperMath.Appendix.A1Lifts

/-! Fixed linear stage labels for the upper construction of E.1. No nonlinear
cover is used: every initial label is a prescribed row value of one fixed matrix. -/
@[expose] public section
namespace PaperMath
namespace LinearStageLessons
noncomputable section
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] {m : ℕ}

omit [Fintype ι] in
theorem restriction_of_earlier_support (stage : ι → Fin m) {j k : Fin m}
    (hjk : j < k) {v : ι → K} (hv : v ∈ prefixSupport stage (j.val + 1)) :
    currentRestriction stage k.val v = 0 := by
  funext i
  exact hv i.val (by rw [i.property]; exact hjk)

omit [Fintype ι] in
/-- In a nonzero dependence, the last block with a nonzero coefficient
combination has a nonzero current restriction. Thus all lifted rows are independent. -/
theorem lifted_rows_independent (stage : ι → Fin m)
    {κ : Fin m → Type*} [∀ j, Fintype (κ j)]
    (v : (Σ j, κ j) → (ι → K))
    (hsupport : ∀ j k, v ⟨j, k⟩ ∈ prefixSupport stage (j.val + 1))
    (hindep : ∀ j, LinearIndependent K (fun k => currentRestriction stage j.val (v ⟨j, k⟩))) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  by_contra hzero
  have hex : ∃ t, a t ≠ 0 := by simpa only [not_forall] using hzero
  let active := Finset.univ.filter (fun j : Fin m => ∃ k, a ⟨j, k⟩ ≠ 0)
  have hactive : active.Nonempty := by
    obtain ⟨⟨j, k⟩, hk⟩ := hex
    exact ⟨j, by simpa [active] using Exists.intro k hk⟩
  let last := active.max' hactive
  have hlast : ∃ k, a ⟨last, k⟩ ≠ 0 := by
    have h := Finset.max'_mem active hactive
    simpa [active] using h
  have hlater (j : Fin m) (hj : last < j) (k : κ j) : a ⟨j, k⟩ = 0 := by
    by_contra hk
    have hjmem : j ∈ active := by simpa [active] using Exists.intro k hk
    exact (not_le_of_gt hj) (Finset.le_max' active j hjmem)
  have hres : (∑ j : Fin m, ∑ k : κ j,
      a ⟨j, k⟩ • currentRestriction stage last.val (v ⟨j, k⟩)) = 0 := by
    have h := congrArg (currentRestriction stage last.val) hsum
    simpa only [map_sum, map_smul, map_zero, Fintype.sum_sigma] using h
  have hother (j : Fin m) (_hj : j ∈ Finset.univ) (hne : j ≠ last) :
      (∑ k : κ j, a ⟨j, k⟩ • currentRestriction stage last.val (v ⟨j, k⟩)) = 0 := by
    rcases lt_or_gt_of_ne hne with hj | hj
    · simp only [restriction_of_earlier_support stage hj (hsupport j _), smul_zero,
        Finset.sum_const_zero]
    · simp only [hlater j hj, zero_smul, Finset.sum_const_zero]
  rw [Finset.sum_eq_single last hother (by simp)] at hres
  have hz := (Fintype.linearIndependent_iff.mp (hindep last)) _ hres
  obtain ⟨k, hk⟩ := hlast
  exact hk (hz k)

variable {ρ : Type*}

/-- The public lifted rows retain their genuine current-block basis and their
knowledge/support membership. -/
structure Data (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2)) where
  lifted : ∀ j, Fin (Module.finrank (ZMod 2) (V j)) → (ι → ZMod 2)
  known : ∀ j k, lifted j k ∈ prefixKnowledge (rowSpace A) stage (j.val + 1)
  independent : ∀ j, LinearIndependent (ZMod 2)
    (fun k => currentRestriction stage j.val (lifted j k))
  span_eq : ∀ j, rowSpace (fun (k : Fin (Module.finrank (ZMod 2) (V j)))
    (i : {i // (stage i).val = j.val}) => lifted j k i.val) = V j

theorem exists_data (A : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m)
    (V : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2))
    (hVW : ∀ j, V j ≤ stageKnowledge (rowSpace A) stage j.val) : Nonempty (Data A stage V) := by
  choose Q hQind hQspan hQrank using fun j => exists_independent_row_matrix (V j)
  have hlift (j : Fin m) (k : Fin (Module.finrank (ZMod 2) (V j))) :
      ∃ v ∈ prefixKnowledge (rowSpace A) stage (j.val + 1),
        currentRestriction stage j.val v = (Q j).row k := by
    exact hVW j ((hQspan j).le (Submodule.subset_span ⟨k, rfl⟩))
  choose lift hknown hrestrict using hlift
  refine ⟨⟨lift, hknown, ?_, ?_⟩⟩
  · intro j
    simpa only [hrestrict] using hQind j
  · intro j
    have he : (fun (k : Fin (Module.finrank (ZMod 2) (V j)))
        (i : {i // (stage i).val = j.val}) => lift j k i.val) = Q j := by
      funext k i
      exact congrFun (hrestrict j k) i
    rw [he]
    exact hQspan j

namespace Data
variable {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m}
variable {V : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2)}

abbrev Rows := Σ j : Fin m, Fin (Module.finrank (ZMod 2) (V j))

def matrix (D : Data A stage V) : Matrix (Rows (V := V)) ι (ZMod 2) :=
  fun r i => D.lifted r.1 r.2 i

def currentMatrix (D : Data A stage V) (j : Fin m) :
    Matrix (Fin (Module.finrank (ZMod 2) (V j))) {i // (stage i).val = j.val} (ZMod 2) :=
  fun k i => D.lifted j k i.val

omit [Fintype ι] in
theorem matrix_independent (D : Data A stage V) : LinearIndependent (ZMod 2) D.matrix.row :=
  lifted_rows_independent stage _ (fun j k => (D.known j k).2) D.independent

omit [Fintype ι] in
theorem matrix_legal (D : Data A stage V) : rowSpace D.matrix ≤ rowSpace A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, k⟩, rfl⟩
  exact (D.known j k).1

theorem matrix_rank (D : Data A stage V) :
    D.matrix.rank = ∑ j : Fin m, Module.finrank (ZMod 2) (V j) := by
  rw [D.matrix_independent.rank_matrix]
  simp [Rows, Fintype.card_sigma]

def recordMap (D : Data A stage V) : (ρ → ZMod 2) →ₗ[ZMod 2] (Rows (V := V) → ZMod 2) :=
  LinearMap.pi (fun r => Classical.choose (exists_recordDecoder A (D.known r.1 r.2).1))

theorem record_factorization (D : Data A stage V) (x : ι → ZMod 2) :
    D.recordMap (A.mulVec x) = D.matrix.mulVec x := by
  funext r
  exact Classical.choose_spec (exists_recordDecoder A (D.known r.1 r.2).1) x

def offset (D : Data A stage V) (j : Fin m) (y : ι → ZMod 2) :
    Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2 :=
  fun k => pastContribution stage j.val (D.lifted j k) y

def cell (D : Data A stage V) (j : Fin m)
    (label : Fin (Module.finrank (ZMod 2) (V j)) → ZMod 2) (y : ι → ZMod 2) :
    Set ({i // (stage i).val = j.val} → ZMod 2) :=
  {z | (D.currentMatrix j).mulVec z = label - D.offset j y}

theorem correct_prefix_contains (D : Data A stage V) (j : Fin m) (x y : ι → ZMod 2)
    (hprefix : ∀ i, (stage i).val < j.val → y i = x i) :
    currentRestriction stage j.val x ∈ D.cell j (fun k => D.matrix.mulVec x ⟨j, k⟩) y := by
  funext k
  change dotProduct (currentRestriction stage j.val (D.lifted j k)) (currentRestriction stage j.val x) =
    dotProduct (D.lifted j k) x - pastContribution stage j.val (D.lifted j k) y
  rw [lifted_value_split stage j.val (D.known j k).2,
    pastContribution_eq_of_prefix_eq stage j.val (D.lifted j k) x y hprefix]
  exact (add_sub_cancel_left _ _).symm

theorem cell_prefix_invariant (D : Data A stage V) (j : Fin m) (label) (y y' : ι → ZMod 2)
    (hprefix : ∀ i, (stage i).val < j.val → y i = y' i) : D.cell j label y = D.cell j label y' := by
  have he : D.offset j y = D.offset j y' := by
    funext k
    exact pastContribution_eq_of_prefix_eq stage j.val (D.lifted j k) y' y hprefix
  simp only [cell, he]

end Data

theorem fiber_eq_translated_kernel {α κ : Type*} [Fintype α]
    (Q : Matrix κ α (ZMod 2)) {c : κ → ZMod 2} {z : α → ZMod 2} (hz : Q.mulVec z = c) :
    {x | Q.mulVec x = c} = (fun v => v + z) '' (LinearMap.ker Q.mulVecLin : Set (α → ZMod 2)) := by
  ext x
  constructor
  · intro hx
    refine ⟨x - z, ?_, sub_add_cancel x z⟩
    change Q.mulVec (x - z) = 0
    rw [Matrix.mulVec_sub, hx, hz, sub_self]
  · rintro ⟨v, hv, rfl⟩
    change Q.mulVec (v + z) = c
    rw [Matrix.mulVec_add, show Q.mulVec v = 0 from hv, hz, zero_add]

theorem fiber_tau {α κ : Type*} [Fintype α]
    (Q : Matrix κ α (ZMod 2)) {c : κ → ZMod 2} {z : α → ZMod 2} (hz : Q.mulVec z = c) :
    tau z {x | Q.mulVec x = c} = tau 0 (orthogonal (rowSpace Q) : Set (α → ZMod 2)) := by
  rw [fiber_eq_translated_kernel Q hz, orthogonal_rowSpace]
  simpa only [zero_add] using tau_translate 0 z (LinearMap.ker Q.mulVecLin : Set (α → ZMod 2))

theorem Data.cell_tau {A : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m}
    {V : ∀ j : Fin m, Submodule (ZMod 2) ({i // (stage i).val = j.val} → ZMod 2)}
    (D : Data A stage V) (j : Fin m) (label y) {z} (hz : z ∈ D.cell j label y) :
    tau z (D.cell j label y) = tau 0 (orthogonal (V j) : Set ({i // (stage i).val = j.val} → ZMod 2)) := by
  have h := fiber_tau (D.currentMatrix j) hz
  change tau z (D.cell j label y) = tau 0
    (orthogonal (rowSpace (D.currentMatrix j)) : Set ({i // (stage i).val = j.val} → ZMod 2)) at h
  rw [show rowSpace (D.currentMatrix j) = V j from D.span_eq j] at h
  exact h

end
end LinearStageLessons
end PaperMath
