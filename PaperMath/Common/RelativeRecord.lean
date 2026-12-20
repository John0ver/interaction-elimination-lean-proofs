module

public import PaperMath.Common.RelationalScale
public import PaperMath.Common.GraphIncidence

/-! F.3. A star of all relative records. The missing bit is the common offset, and every even row is available from these records. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked
variable {ι : Type} [Fintype ι] {m r : ℕ}

abbrev Other (a : ι) := {i : ι // i ≠ a}

def star (a : ι) : Matrix (Other a) ι (ZMod 2) :=
  fun i => Pi.single i.val 1 + Pi.single a 1

theorem record (a : ι) (x : ι → ZMod 2) (i : Other a) :
    (star a).mulVec x i = x i.val + x a := by
  simp only [Matrix.mulVec_apply,Matrix.row,star,add_dotProduct,single_dotProduct,one_mul]

theorem opposite (a : ι) (x : ι → ZMod 2) :
    (star a).mulVec (x+1) = (star a).mulVec x ∧ ∀ i, (x+1) i ≠ x i := by
  constructor
  · funext i
    rw [record,record,Pi.add_apply,Pi.add_apply,Pi.one_apply,Pi.one_apply,add_add_add_comm,
      CharTwo.add_self_eq_zero,add_zero]
  · intro i
    simp

theorem difference (a : ι) (x : ι → ZMod 2) :
    (star a).mulVec x = 0 ↔ ∀ i, x i = x a := by
  constructor
  · intro h i
    by_cases hi : i = a
    · rw [hi]
    have hh := congrFun h ⟨i,hi⟩
    rw [record,Pi.zero_apply] at hh
    exact add_right_cancel (hh.trans (CharTwo.add_self_eq_zero (x a)).symm)
  · intro h
    funext i
    rw [record,h i.val,CharTwo.add_self_eq_zero,Pi.zero_apply]

theorem kernel (a : ι) :
    LinearMap.ker (star a).mulVecLin = Submodule.span (ZMod 2) {(1 : ι → ZMod 2)} := by
  ext x
  change (star a).mulVec x = 0 ↔ _
  rw [difference,Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨x a,by funext i; simp [h i]⟩
  · rintro ⟨c,rfl⟩ i
    simp

theorem even (a : ι) (v : ι → ZMod 2) :
    v ∈ rowSpace (star a) ↔ ∑ i, v i = 0 := by
  have h1 : (1 : ι → ZMod 2) ∈ orthogonal (rowSpace (star a)) := by
    rw [orthogonal_rowSpace,kernel]
    exact Submodule.subset_span rfl
  constructor
  · intro h
    have h' : dotProduct v (1 : ι → ZMod 2) = 0 := h1 v h
    simpa [dotProduct] using h'
  · intro h
    rw [← orthogonal_orthogonal (rowSpace (star a))]
    intro x hx
    rw [orthogonal_rowSpace,kernel,Submodule.mem_span_singleton] at hx
    obtain ⟨c,rfl⟩ := hx
    change dotProduct (c • (1 : ι → ZMod 2)) v = 0
    simp [dotProduct,← Finset.mul_sum,h]

theorem rank_sum (a : ι) : (star a).rank + 1 = Fintype.card ι := by
  let _ : Nonempty ι := ⟨a⟩
  have hh := (star a).mulVecLin.finrank_range_add_finrank_ker
  rw [kernel,finrank_span_singleton (one_ne_zero : (1 : ι → ZMod 2) ≠ 0),Module.finrank_pi] at hh
  exact hh

theorem star_independent (a : ι) : LinearIndependent (ZMod 2) (star a).row := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  apply Eq.trans _ (star a).rank_eq_finrank_span_row
  unfold Other
  change Fintype.card {i : ι // ¬ i = a} = _
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_subtype_eq]
  have := rank_sum a
  omega

abbrev World (m r : ℕ) := Pos (m+1) (r+1)
abbrev anchor (m r : ℕ) : World m r := (0,0)
abbrev A (m r : ℕ) := star (anchor m r)
abbrev time (m r : ℕ) : World m r → Fin (m+1) := stage
abbrev K (j : Fin (m+1)) (r : ℕ) := stageKnowledge (rowSpace (A m r)) (time m r) j.val

theorem null (m r : ℕ) : Fintype.card (World m r) - (A m r).rank = 1 := by
  have h := rank_sum (anchor m r)
  unfold A
  omega

end
end PaperMath.Relative
