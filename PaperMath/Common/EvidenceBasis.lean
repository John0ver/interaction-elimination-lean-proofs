module

public import PaperMath.Theorem31

/-! N.4. A blockwise invertible change of evidence coordinates.
Index and stage order are unchanged. The inverse determines both the
matrix for the expert and the complete-submission transformation. -/
@[expose] public section
namespace PaperMath.Evidence
noncomputable section
open Fees
open scoped Classical
variable {ι ρ : Type*} {m : ℕ}

abbrev Block (d : ι → Fin m) (j : Fin m) := {i // d i = j}
abbrev Word (ι : Type*) := ι → ZMod 2
abbrev Basis (d : ι → Fin m) := ∀ j, Word (Block d j) ≃ₗ[ZMod 2] Word (Block d j)

variable {d : ι → Fin m} (T : Basis d)

def part (d : ι → Fin m) (j : Fin m) (x : Word ι) : Word (Block d j) :=
  fun i => x i.val

def pack (T : Basis d) (x : Word ι) : Word ι :=
  fun i => T (d i) (part d (d i) x) ⟨i,rfl⟩

theorem read (j : Fin m) (x : Word ι) : part d j (pack T x) = T j (part d j x) := by
  funext i
  obtain ⟨i,hi⟩ := i
  subst j
  rfl

theorem ext {x y : Word ι} (h : ∀ j, part d j x = part d j y) : x = y :=
  funext fun i => congrFun (h (d i)) ⟨i,rfl⟩

def basisMap : Word ι ≃ₗ[ZMod 2] Word ι where
  toFun := pack T
  invFun := pack (d := d) (fun j => (T j).symm)
  left_inv x := ext (d := d) (fun j => by rw [read,read,LinearEquiv.symm_apply_apply])
  right_inv x := ext (d := d) (fun j => by rw [read,read,LinearEquiv.apply_symm_apply])
  map_add' x y := by
    funext i
    change T (d i) (part d (d i) x + part d (d i) y) ⟨i,rfl⟩ = _
    rw [map_add]
    rfl
  map_smul' c x := by
    funext i
    change T (d i) (c • part d (d i) x) ⟨i,rfl⟩ = _
    rw [map_smul]
    rfl

theorem submission (x : Word ι) (j : Fin m) (v : Word (Block d j)) :
    (T j).symm v = part d j x ↔ v = part d j (basisMap T x) := by
  rw [show basisMap T x = pack T x from rfl,read]
  exact (T j).symm_apply_eq

variable [Fintype ι]

def reform (A : Matrix ρ ι (ZMod 2)) := A * LinearMap.toMatrix' (basisMap T).symm.toLinearMap

theorem record (A : Matrix ρ ι (ZMod 2)) (z : Word ι) :
    (reform T A).mulVec z = A.mulVec ((basisMap T).symm z) := by
  rw [reform,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

theorem original (A : Matrix ρ ι (ZMod 2)) (x : Word ι) :
    (reform T A).mulVec (basisMap T x) = A.mulVec x := by
  rw [record,LinearEquiv.symm_apply_apply]

theorem legal {κ : Type*} (A : Matrix ρ ι (ZMod 2)) (S : Matrix κ ι (ZMod 2)) :
    rowSpace (reform T S) ≤ rowSpace (reform T A) ↔ rowSpace S ≤ rowSpace A := by
  have h (M : Matrix ρ ι (ZMod 2)) (N : Matrix κ ι (ZMod 2)) :
      rowSpace N ≤ rowSpace M ↔
      ∀ x : Word ι, M.mulVec x = 0 → N.mulVec x = 0 := by
    constructor
    · intro h x hx
      have hx' : x ∈ orthogonal (rowSpace M) := by rw [orthogonal_rowSpace]; exact hx
      have hx'' : x ∈ orthogonal (rowSpace N) := fun v hv => hx' v (h hv)
      rw [orthogonal_rowSpace] at hx''
      exact hx''
    · intro he v hv
      rw [← orthogonal_orthogonal (rowSpace M)]
      intro x hx
      rw [orthogonal_rowSpace] at hx
      have hx' : x ∈ orthogonal (rowSpace N) := by rw [orthogonal_rowSpace]; exact he x hx
      change dotProduct x v = 0
      rw [dotProduct_comm]
      exact hx' _ hv
  rw [h,h]
  constructor
  · intro he x hx
    have ht := he (basisMap T x)
    rw [original,original] at ht
    exact ht hx
  · intro he x
    rw [record,record]
    exact he _

def pull (f : Profile ι) : Profile ι := fun x b => f (basisMap T x) b

theorem worst_pull (f : Profile ι) : worst (pull T f) = worst f := by
  refine le_antisymm ((worst_le _).mpr fun x b => le_worst f _ b) ((worst_le _).mpr ?_)
  intro z b
  obtain ⟨x,rfl⟩ := (basisMap T).surjective z
  exact le_worst (pull T f) x b

theorem risk (f : Profile ι) (δ : ℝ) :
    (∀ x b, pull T f x b ≤ δ) ↔ (∀ z b, f z b ≤ δ) := by
  rw [← worst_le,← worst_le,worst_pull]

theorem optimum_eq (S : Set (Profile ι)) : optimum (pull T '' S) = optimum S := by
  unfold optimum
  rw [Set.image_image]
  simp only [worst_pull]

end
end PaperMath.Evidence
