module

public import PaperMath.Common.PowerSyndrome

/-! The mathematical part of J.3 on physical pp. 70–71 of the final PDF.
Exact syndromes, minimal locator, inverse roots, final membership and distance.
Only the existence and correctness of the mathematical recovery map are at issue. -/
@[expose] public section
namespace PaperMath.PowerLocator
noncomputable section
open Polynomial
open scoped Classical
variable {r t : ℕ} {ρ σ K : Type*} [Field K]

def scan (a : Fin r → K) (P : K[X]) : Finset (Fin r) :=
  Finset.univ.filter (fun i => P.reverse.eval (a i)⁻¹ = 0)

def supportWord (s : Finset (Fin r)) : Word r := fun i => if i ∈ s then 1 else 0

theorem supportWord_binarySupport (e : Word r) : supportWord (binarySupport e) = e := by
  funext i
  simp only [supportWord, binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize e i = b
  fin_cases b
  · change (if (0 : ZMod 2) ≠ 0 then (1 : ZMod 2) else 0) = 0
    simp
  · change (if (1 : ZMod 2) ≠ 0 then (1 : ZMod 2) else 0) = 1
    simp

@[simp] theorem support_supportWord (s : Finset (Fin r)) : binarySupport (supportWord s) = s := by
  ext i
  simp [binarySupport, supportWord]

/-- The two acceptance checks in J.20. The candidate word is determined
from the inverse roots of the first consistent polynomial. -/
def checkedWord (a : Fin r → K) (H : Matrix ρ (Fin r) (ZMod 2))
    (d : ρ → ZMod 2) (P : K[X]) : Option (Word r) :=
  if (scan a P).card = P.natDegree ∧ H.mulVec (supportWord (scan a P)) = d then
    some (supportWord (scan a P)) else none

def errorWord (a : Fin r → K) (t : ℕ) (H : Matrix ρ (Fin r) (ZMod 2))
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (d : ρ → ZMod 2) : Option (Word r) :=
  if h : ∃ P, FirstSolution (syndromes a L d) t P then
    checkedWord a H d (Classical.choose h) else none

theorem errorWord_sound (a : Fin r → K) (t : ℕ) (H : Matrix ρ (Fin r) (ZMod 2))
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (d : ρ → ZMod 2) (e : Word r)
    (he : errorWord a t H L d = some e) :
    H.mulVec e = d ∧ (binarySupport e).card ≤ t := by
  unfold errorWord at he
  split at he
  · rename_i h
    have hp := Classical.choose_spec h
    unfold checkedWord at he
    split at he
    · rename_i hc
      cases Option.some.inj he
      exact ⟨hc.2, by rw [support_supportWord, hc.1]; exact hp.1.2.1⟩
    · contradiction
  · contradiction

variable [Algebra (ZMod 2) K] [CharP K 2]
variable {a : Fin r → K} {H : Matrix ρ (Fin r) (ZMod 2)}
    {coord : (Fin t → K) ≃ₗ[ZMod 2] (σ → ZMod 2)}

theorem errorWord_iff (hrow : rowSpace H = rowSpace (expanded a t coord))
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (hL : ∀ d, H.mulVec (L d) = d)
    (d : ρ → ZMod 2) (e : Word r) :
    errorWord a t H L d = some e ↔ H.mulVec e = d ∧ (binarySupport e).card ≤ t := by
  refine ⟨errorWord_sound a t H L d e, ?_⟩
  rintro ⟨he,hwt⟩
  have hS := syndromes_represent hrow L hL he
  have hex : ∃ P, FirstSolution (syndromes a L d) t P :=
    exists_firstSolution ⟨_, hS.consistent_nodal hwt⟩
  have heq := (firstSolution_iff hS ha hne hwt).mp (Classical.choose_spec hex)
  rw [errorWord, dite_eq_left hex, heq, checkedWord, scan, nodal_scan ha hne,
    supportWord_binarySupport, Lagrange.natDegree_nodal, ite_eq_left ⟨rfl,he⟩]

/-- In characteristic two subtraction of the proposal is its addition. -/
def recover (a : Fin r → K) (t : ℕ) (H : Matrix ρ (Fin r) (ZMod 2))
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (s : ρ → ZMod 2) (y : Word r) : Option (Word r) :=
  (errorWord a t H L (s - H.mulVec y)).map (fun e => e + y)

theorem recover_iff (hrow : rowSpace H = rowSpace (expanded a t coord))
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (hL : ∀ d, H.mulVec (L d) = d)
    (s : ρ → ZMod 2) (y z : Word r) :
    recover a t H L s y = some z ↔ H.mulVec z = s ∧ (binarySupport (z-y)).card ≤ t := by
  rw [recover, Option.map_eq_some_iff]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨h1,h2⟩ := (errorWord_iff hrow ha hne L hL _ e).mp he
    rw [Matrix.mulVec_add, h1, sub_add_cancel, add_sub_cancel_right]
    exact ⟨rfl,h2⟩
  · rintro ⟨h1,h2⟩
    refine ⟨z-y, (errorWord_iff hrow ha hne L hL _ _).mpr ⟨?_,h2⟩, sub_add_cancel z y⟩
    rw [Matrix.mulVec_sub,h1]

theorem recover_none_iff (hrow : rowSpace H = rowSpace (expanded a t coord))
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (hL : ∀ d, H.mulVec (L d) = d)
    (s : ρ → ZMod 2) (y : Word r) :
    recover a t H L s y = none ↔ ¬∃ z, H.mulVec z = s ∧ (binarySupport (z-y)).card ≤ t := by
  simp_rw [← recover_iff hrow ha hne L hL]
  cases recover a t H L s y <;> simp

theorem unique_in_ball (hrow : rowSpace H = rowSpace (expanded a t coord))
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r) (hL : ∀ d, H.mulVec (L d) = d)
    (s : ρ → ZMod 2) (y z z' : Word r)
    (hz : H.mulVec z = s ∧ (binarySupport (z-y)).card ≤ t)
    (hz' : H.mulVec z' = s ∧ (binarySupport (z'-y)).card ≤ t) : z = z' :=
  Option.some.inj (((recover_iff hrow ha hne L hL s y z).mpr hz).symm.trans
    ((recover_iff hrow ha hne L hL s y z').mpr hz'))

/-- Lemma J.3. Independent of the basis of the binary expansion, and valid
also at radius zero, for a zero syndrome, and when 2t ≥ r. -/
theorem appendix_J3 [Fintype ρ] (hrow : rowSpace H = rowSpace (expanded a t coord))
    (hr : H.rank = Fintype.card ρ) (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) :
    (∀ x : Word r, x ≠ 0 → H.mulVec x = 0 → 2*t+1 ≤ (binarySupport x).card) ∧
    (r ≤ 2*t → ∀ x : Word r, H.mulVec x = 0 → x = 0) ∧
    ∃ (B : Matrix σ ρ (ZMod 2)) (L : (ρ → ZMod 2) →ₗ[ZMod 2] Word r),
      expanded a t coord = B * H ∧ (∀ d, H.mulVec (L d) = d) ∧
      (∀ d, B.mulVec d = coord (powerCheckLinearMap a t (L d))) ∧
      ∀ s y, (∀ z, recover a t H L s y = some z ↔
          H.mulVec z = s ∧ (binarySupport (z-y)).card ≤ t) ∧
        (recover a t H L s y = none ↔ ¬∃ z, H.mulVec z = s ∧ (binarySupport (z-y)).card ≤ t) ∧
        (∀ z z', (H.mulVec z = s ∧ (binarySupport (z-y)).card ≤ t) →
          (H.mulVec z' = s ∧ (binarySupport (z'-y)).card ≤ t) → z = z') := by
  obtain ⟨L,hL⟩ := right_section H hr
  obtain ⟨B,hB,hBL⟩ := factor_rows hrow L hL
  exact ⟨kernel_weight hrow ha hne, kernel_trivial hrow ha hne, B, L, hB, hL,
    fun d => (hBL d).trans (expanded_apply _ _ _ _), fun s y =>
      ⟨recover_iff hrow ha hne L hL s y, recover_none_iff hrow ha hne L hL s y,
        unique_in_ball hrow ha hne L hL s y⟩⟩

end
end PaperMath.PowerLocator
