module

public import PaperMath.Common.Knowledge
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

namespace PaperMath

variable {K ι : Type*} [Field K] [Fintype ι] {m : ℕ}

/-- Standard coordinate dot product, including characteristic two. -/
def coordinatePairing : LinearMap.BilinForm K (ι → K) := dotProductBilin K K

def orthogonal (E : Submodule K (ι → K)) : Submodule K (ι → K) :=
  (coordinatePairing (K := K) (ι := ι)).orthogonal E

theorem coordinatePairing_refl :
    (coordinatePairing (K := K) (ι := ι)).IsRefl := by
  intro x y h
  change dotProduct y x = 0
  change dotProduct x y = 0 at h
  exact (dotProduct_comm y x).trans h

theorem coordinatePairing_nondegenerate :
    (coordinatePairing (K := K) (ι := ι)).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i
    change x i = 0
    have h := hx (Pi.single i 1)
    change dotProduct x (Pi.single i 1) = 0 at h
    simpa only [dotProduct_single, mul_one] using h
  · intro x hx
    funext i
    change x i = 0
    have h := hx (Pi.single i 1)
    change dotProduct (Pi.single i 1) x = 0 at h
    simpa only [single_dotProduct, one_mul] using h

theorem mem_orthogonal_iff (E : Submodule K (ι → K)) (x : ι → K) :
    x ∈ orthogonal E ↔ ∀ v ∈ E, dotProduct v x = 0 := Iff.rfl

@[simp] theorem orthogonal_orthogonal (E : Submodule K (ι → K)) :
    orthogonal (orthogonal E) = E :=
  LinearMap.BilinForm.orthogonal_orthogonal
    coordinatePairing_nondegenerate coordinatePairing_refl E

theorem orthogonal_sup (E F : Submodule K (ι → K)) :
    orthogonal (E ⊔ F) = orthogonal E ⊓ orthogonal F :=
  Submodule.orthogonalBilin_sup E F

theorem orthogonal_inf (E F : Submodule K (ι → K)) :
    orthogonal (E ⊓ F) = orthogonal E ⊔ orthogonal F := by
  have h : orthogonal (orthogonal E ⊔ orthogonal F) = E ⊓ F := by
    rw [orthogonal_sup, orthogonal_orthogonal, orthogonal_orthogonal]
  rw [← h, orthogonal_orthogonal]

/-- Vectors with zero coordinates in all earlier blocks. -/
def suffixSupport (stage : ι → Fin m) (t : ℕ) : Submodule K (ι → K) where
  carrier := {v | ∀ i, (stage i).val < t → v i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c v hv i hi
    change c * v i = 0
    rw [hv i hi, mul_zero]

theorem orthogonal_prefixSupport (stage : ι → Fin m) (t : ℕ) :
    orthogonal (prefixSupport (K := K) stage t) = suffixSupport stage t := by
  classical
  ext x
  constructor
  · intro hx i hi
    have he : Pi.single i (1 : K) ∈ prefixSupport stage t := by
      intro k hk
      have hki : k ≠ i := by
        intro h
        subst k
        omega
      simp [hki]
    have h := (mem_orthogonal_iff _ _).mp hx _ he
    simpa only [single_dotProduct, one_mul] using h
  · intro hx v hv
    change ∑ i, v i * x i = 0
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : (stage i).val < t
    · rw [hx i h, mul_zero]
    · rw [hv i (by omega), zero_mul]

/-- Include a current-block vector by putting zero on every other block. -/
def currentExtension (stage : ι → Fin m) (j : ℕ) :
    ({i // (stage i).val = j} → K) →ₗ[K] (ι → K) where
  toFun b i := if h : (stage i).val = j then b ⟨i, h⟩ else 0
  map_add' := by
    intro a b
    funext i
    dsimp
    split <;> simp
  map_smul' := by
    intro c b
    funext i
    dsimp
    split <;> simp

omit [Fintype ι] in
@[simp] theorem currentRestriction_extension (stage : ι → Fin m) (j : ℕ)
    (b : {i // (stage i).val = j} → K) :
    currentRestriction stage j (currentExtension stage j b) = b := by
  funext i
  simp [currentRestriction, currentExtension, i.property]

theorem currentExtension_dot (stage : ι → Fin m) (j : ℕ) (v : ι → K)
    (b : {i // (stage i).val = j} → K) :
    dotProduct v (currentExtension stage j b) =
      dotProduct (currentRestriction stage j v) b := by
  classical
  change (∑ i, v i * currentExtension stage j b i) =
    ∑ i : {i // (stage i).val = j}, v i.val * b i
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => (stage i).val = j)
    (fun i => v i * currentExtension stage j b i)]
  have hgood :
      (∑ i : {i // (stage i).val = j}, v i.val * currentExtension stage j b i.val) =
        ∑ i : {i // (stage i).val = j}, v i.val * b i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [currentExtension, i.property]
  have hbad :
      (∑ i : {i // ¬ (stage i).val = j}, v i.val * currentExtension stage j b i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [currentExtension, i.property]
  rw [hgood, hbad, add_zero]

omit [Fintype ι] in
theorem currentExtension_suffix (stage : ι → Fin m) (j : ℕ)
    (b : {i // (stage i).val = j} → K) :
    currentExtension stage j b ∈ suffixSupport stage j := by
  intro i hi
  have hne : (stage i).val ≠ j := Nat.ne_of_lt hi
  simp [currentExtension, hne]

theorem mem_stageOrthogonal_iff_extension (E : Submodule K (ι → K))
    (stage : ι → Fin m) (j : ℕ) (b : {i // (stage i).val = j} → K) :
    b ∈ orthogonal (stageKnowledge E stage j) ↔
      currentExtension stage j b ∈ orthogonal (prefixKnowledge E stage (j + 1)) := by
  constructor
  · intro hb v hv
    change dotProduct v (currentExtension stage j b) = 0
    rw [currentExtension_dot]
    exact hb _ ⟨v, hv, rfl⟩
  · intro he w hw
    obtain ⟨v, hv, rfl⟩ := hw
    change dotProduct (currentRestriction stage j v) b = 0
    rw [← currentExtension_dot]
    exact he v hv

/-- Equation (A.2) in row-subspace form. The current invisible alternatives are
exactly projections of globally invisible vectors with a fixed earlier prefix. -/
theorem stageKnowledge_orthogonal (E : Submodule K (ι → K))
    (stage : ι → Fin m) (j : ℕ) :
    orthogonal (stageKnowledge E stage j) =
      (orthogonal E ⊓ suffixSupport stage j).map (currentRestriction stage j) := by
  classical
  ext b
  constructor
  · intro hb
    have he := (mem_stageOrthogonal_iff_extension E stage j b).mp hb
    rw [prefixKnowledge, orthogonal_inf, orthogonal_prefixSupport] at he
    obtain ⟨k, hk, f, hf, hsum⟩ := Submodule.mem_sup.mp he
    have hkpast : k ∈ suffixSupport stage j := by
      intro i hi
      have hfzero := hf i (Nat.lt_succ_of_lt hi)
      have hezero := currentExtension_suffix stage j b i hi
      have h := congrFun hsum i
      change k i + f i = currentExtension stage j b i at h
      rw [hfzero, hezero, add_zero] at h
      exact h
    have hfcur : currentRestriction stage j f = 0 := by
      funext i
      exact hf i.val (by rw [i.property]; exact Nat.lt_succ_self j)
    have hcur := congrArg (currentRestriction (K := K) stage j) hsum
    rw [map_add, hfcur, add_zero, currentRestriction_extension] at hcur
    exact ⟨k, ⟨hk, hkpast⟩, hcur⟩
  · rintro ⟨k, ⟨hk, hkpast⟩, rfl⟩
    apply (mem_stageOrthogonal_iff_extension E stage j _).mpr
    rw [prefixKnowledge, orthogonal_inf, orthogonal_prefixSupport]
    let e := currentExtension stage j (currentRestriction stage j k)
    have hg : k - e ∈ suffixSupport stage (j + 1) := by
      intro i hi
      change k i - e i = 0
      by_cases hcur : (stage i).val = j
      · simp [e, currentExtension, currentRestriction, hcur]
      · have hz := hkpast i (by omega)
        simp [e, currentExtension, hcur, hz]
    refine Submodule.mem_sup.mpr ⟨k, hk, -(k - e),
      (suffixSupport (K := K) stage (j + 1)).neg_mem hg, ?_⟩
    simpa only [sub_eq_add_neg] using sub_sub_cancel k e

end PaperMath
