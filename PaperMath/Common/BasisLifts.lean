module

public import PaperMath.Common.Knowledge
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

namespace PaperMath

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- A basis of the kernel of a surjective map extends by lifts of a target
basis. This is precisely the basis-selection step used in Lemma A.1. -/
theorem exists_basis_extension_of_surjective (f : V →ₗ[K] W)
    (hf : Function.Surjective f) :
    ∃ (bk : Module.Basis (Fin (Module.finrank K (LinearMap.ker f))) K (LinearMap.ker f))
      (bw : Module.Basis (Fin (Module.finrank K W)) K W)
      (bv : Module.Basis
        (Fin (Module.finrank K (LinearMap.ker f)) ⊕ Fin (Module.finrank K W)) K V),
      (∀ i, bv (Sum.inl i) = (bk i).val) ∧
      (∀ i, f (bv (Sum.inr i)) = bw i) := by
  classical
  obtain ⟨g, hfg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hfg' : ∀ w, f (g w) = w := fun w => congrArg (fun h : W →ₗ[K] W => h w) hfg
  let h : ((LinearMap.ker f) × W) →ₗ[K] V := (LinearMap.ker f).subtype.coprod g
  have hh : Function.Bijective h := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ heq
      have ha : f a.val = 0 := a.property
      have hc : f c.val = 0 := c.property
      have hbd := congrArg f heq
      change f (a.val + g b) = f (c.val + g d) at hbd
      rw [map_add, map_add, ha, hc, hfg', hfg', zero_add, zero_add] at hbd
      apply Prod.ext
      · apply Subtype.ext
        change a.val + g b = c.val + g d at heq
        rw [hbd] at heq
        exact add_right_cancel heq
      · exact hbd
    · intro x
      have hk : x - g (f x) ∈ LinearMap.ker f := by
        change f (x - g (f x)) = 0
        rw [map_sub, hfg', sub_self]
      refine ⟨(⟨x - g (f x), hk⟩, f x), ?_⟩
      change x - g (f x) + g (f x) = x
      exact sub_add_cancel _ _
  let e : ((LinearMap.ker f) × W) ≃ₗ[K] V := LinearEquiv.ofBijective h hh
  let bk := Module.finBasis K (LinearMap.ker f)
  let bw := Module.finBasis K W
  let bv := (bk.prod bw).map e
  refine ⟨bk, bw, bv, ?_, ?_⟩
  · intro i
    change h (bk.prod bw (Sum.inl i)) = (bk i).val
    change (bk.prod bw (Sum.inl i)).1.val + g (bk.prod bw (Sum.inl i)).2 = _
    rw [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
      map_zero, add_zero]
  · intro i
    change f (h (bk.prod bw (Sum.inr i))) = bw i
    change f ((bk.prod bw (Sum.inr i)).1.val + g (bk.prod bw (Sum.inr i)).2) = _
    rw [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
    change f (0 + g (bw i)) = bw i
    rw [zero_add, hfg']

end PaperMath
