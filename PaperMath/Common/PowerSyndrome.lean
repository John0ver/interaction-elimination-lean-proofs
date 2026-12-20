module

public import PaperMath.Common.PowerCheckGeometry
public import PaperMath.Common.PowerLocator
public import PaperMath.Appendix.A1Matrix

/-! J.17–J.18. A change of independent binary rows leaves every power
syndrome fixed. All positive checks through 2t are functions of the given
binary syndrome. No zeroth power is required. -/
@[expose] public section
namespace PaperMath.PowerLocator
noncomputable section
open scoped Classical
variable {r t : ℕ} {ρ σ K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype ρ]

abbrev Word (r : ℕ) := Fin r → ZMod 2

/-- A concrete binary expansion, in any choice of binary coordinates. -/
def expanded (a : Fin r → K) (t : ℕ) (coord : (Fin t → K) ≃ₗ[ZMod 2] (σ → ZMod 2)) :
    Matrix σ (Fin r) (ZMod 2) :=
  LinearMap.toMatrix' (coord.toLinearMap.comp (powerCheckLinearMap a t))

theorem expanded_apply (a : Fin r → K) (t : ℕ) (coord : (Fin t → K) ≃ₗ[ZMod 2] (σ → ZMod 2))
    (x : Word r) : (expanded a t coord).mulVec x = coord (powerCheckLinearMap a t x) := by
  rw [expanded, LinearMap.toMatrix'_mulVec]
  rfl

theorem right_section (H : Matrix ρ (Fin r) (ZMod 2)) (hr : H.rank = Fintype.card ρ) :
    ∃ L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r, ∀ d, H.mulVec (L d) = d := by
  have htop : LinearMap.range H.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card]; exact hr)
  obtain ⟨L, hL⟩ := H.mulVecLin.exists_rightInverse_of_surjective htop
  exact ⟨L, fun d => DFunLike.congr_fun hL d⟩

omit [Fintype ρ] in
theorem equal_labels {H : Matrix ρ (Fin r) (ZMod 2)} {H₀ : Matrix σ (Fin r) (ZMod 2)}
    (hrow : rowSpace H = rowSpace H₀) {x y : Word r} (he : H.mulVec x = H.mulVec y) :
    H₀.mulVec x = H₀.mulVec y := by
  have hk : x - y ∈ LinearMap.ker H.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, he, sub_self]
  rw [← orthogonal_rowSpace, hrow, orthogonal_rowSpace, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at hk
  exact hk

theorem factor_rows {H : Matrix ρ (Fin r) (ZMod 2)} {H₀ : Matrix σ (Fin r) (ZMod 2)}
    (hrow : rowSpace H = rowSpace H₀) (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r)
    (hL : ∀ d, H.mulVec (L d) = d) :
    ∃ B : Matrix σ ρ (ZMod 2), H₀ = B * H ∧ ∀ d, B.mulVec d = H₀.mulVec (L d) := by
  let B := LinearMap.toMatrix' (H₀.mulVecLin.comp L)
  have hB : ∀ d, B.mulVec d = H₀.mulVec (L d) := by
    intro d
    rw [show B = _ from rfl, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨B, ?_, hB⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, hB]
  exact equal_labels hrow (hL _).symm

variable {a : Fin r → K} {H : Matrix ρ (Fin r) (ZMod 2)}
    {coord : (Fin t → K) ≃ₗ[ZMod 2] (σ → ZMod 2)}

omit [Fintype ρ] in
theorem odd_of_label (hrow : rowSpace H = rowSpace (expanded a t coord))
    {x y : Word r} (he : H.mulVec x = H.mulVec y) (l : ℕ) (hl : l < t) :
    supportPowerSum a (binarySupport x) (2*l+1) =
      supportPowerSum a (binarySupport y) (2*l+1) := by
  have hh := equal_labels hrow he
  rw [expanded_apply, expanded_apply] at hh
  have h := congrFun (coord.injective hh) (⟨l,hl⟩ : Fin t)
  simpa only [powerCheckLinearMap_apply, binaryPowerCheck_eq_support] using h

/-- A right section supplies a representative. Its support can be arbitrarily
large. All needed syndromes agree with those of every error of the same label. -/
def syndromes (a : Fin r → K) (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r)
    (d : ρ → ZMod 2) (k : ℕ) : K := supportPowerSum a (binarySupport (L d)) k

variable [CharP K 2]

omit [Fintype ρ] in
theorem syndromes_represent (hrow : rowSpace H = rowSpace (expanded a t coord))
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (hL : ∀ d, H.mulVec (L d) = d)
    {e : Word r} {d : ρ → ZMod 2} (he : H.mulVec e = d) :
    Represents (syndromes a L d) t a (binarySupport e) := by
  apply represents_of_odd
  · exact odd_of_label hrow ((hL d).trans he.symm)
  · intro k _ _
    exact supportPowerSum_double a (binarySupport (L d)) k

omit [Fintype ρ] in
theorem kernel_weight (hrow : rowSpace H = rowSpace (expanded a t coord))
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (x : Word r)
    (hx : x ≠ 0) (hk : H.mulVec x = 0) : 2*t+1 ≤ (binarySupport x).card := by
  apply binaryPowerChecks_min_weight a ha hne t x hx
  intro l hl
  rw [binaryPowerCheck_eq_support, odd_of_label hrow (y := 0) (hk.trans (by simp)) l hl]
  simp [supportPowerSum, binarySupport]

omit [Fintype ρ] in
theorem kernel_trivial (hrow : rowSpace H = rowSpace (expanded a t coord))
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) (hr : r ≤ 2*t)
    (x : Word r) (hk : H.mulVec x = 0) : x = 0 := by
  by_contra hx
  have hw := kernel_weight hrow ha hne x hx hk
  have hc := Finset.card_le_univ (binarySupport x)
  rw [Fintype.card_fin] at hc
  omega

end
end PaperMath.PowerLocator
