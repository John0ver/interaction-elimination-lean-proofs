module

public import PaperMath.Appendix.L5
public import PaperMath.Common.FixedTest
public import PaperMath.Common.GraphCorrectionFee

/-! L.35–L.36. Specialize the common-mass experiment to the graph decoder. The number of reached proposals and the probability of a fallback are controlled on the same law as the fee. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Correction
variable {g b : ℕ} {p : Fin r → ℝ} {δ : ℝ} {H : Mat b r} {s : Bits b}

abbrev Verification (H : Mat b r) (s : Bits b) (p : Fin r → ℝ) (g : ℕ) (δ : ℝ) :=
  FixedMass.Family (cell H s) p (height δ) ((r:ℝ)/g)

theorem graph_verification (hs : Distance H g) (hg : 1 ≤ g)
    (hu : ¬(cell H s).Subsingleton) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8) :
    Nonempty (Verification H s p g δ) := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  apply FixedMass.family_exists hu p hp (height δ) (appendix_J6 hd he).1
    (a := fun _ => 1/(g:ℝ)) (fun _ hz => hs.certificate hg s hz)
  · exact fun _ => div_le_self zero_le_one hg'
  · simp [certificateMass,div_eq_mul_inv]

def freshTest (hp : Noise p) (F : Verification H s p g δ) : Test (Fin r) :=
  FixedMass.test (adjust H s) hp F (samples δ) (retries r) (fallback r δ)

def GraphTest (H : Mat b r) (s : Bits b) (p : Fin r → ℝ) (g : ℕ) (δ : ℝ)
    (E : Test (Fin r)) : Prop :=
  (∃ z ∈ cell H s, (∀ x ∈ cell H s, z = x) ∧ E = immediate z) ∨
  ∃ (hp : Noise p) (F : Verification H s p g δ), E = freshTest hp F

theorem Accurate.success (ha : Accurate H p δ) (x : Bits r) (hx : x ∈ cell H s) :
    FixedMass.Success (adjust H s) p x (samples δ) :=
  FixedMass.success_of_sum (adjust H s) p x (samples δ) inferInstance (ha.pointwise s hx)

theorem reach_bounds (hr : 16 ≤ r) (hp : Noise p) (ha : Accurate H p δ)
    (F : Verification H s p g δ) (x : Bits r) (hx : x ∈ cell H s) :
    FixedMass.Reached (adjust H s) F x (samples δ) (retries r) (1/(r:ℝ)^3) :=
  FixedMass.reached (adjust H s) hp F x hx (ha.success x hx) (retries_spec hr).2.2.2.2

theorem fresh_cap (hr : 16 ≤ r) (hg : 1 ≤ g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8)
    (F : Verification H s p g δ) :
    ∀ v, ((freshTest hp F).calls v:ℝ) ≤ hardCap r (Real.log (1/δ)) := by
  have htr : (r:ℝ)/g ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hg)
  have h := FixedMass.test_limit (adjust H s) hp F htr (by rwa [Fintype.card_fin]) hd he
  rw [Fintype.card_fin] at h
  exact h

theorem fresh_bounds (hr : 16 ≤ r) (hg : 1 ≤ g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8)
    (ha : Accurate H p δ) (F : Verification H s p g δ) (x : Bits r) (hx : x ∈ cell H s) :
    (freshTest hp F).error x ≤ δ ∧
    (freshTest hp F).mean x ≤ graphCharge r g (Real.log (1/δ)) := by
  have h := FixedMass.test_bounds (adjust H s) hp F (appendix_J6 hd he).1
    x hx (ha.success x hx) (fallback_bound hr hd he).1 (retries r)
  rw [Fintype.card_fin] at h
  exact ⟨h.1.trans (total_error hr hd he),h.2.trans (graph_charge_bound hr hg hd he)⟩

end
end PaperMath.Graph
