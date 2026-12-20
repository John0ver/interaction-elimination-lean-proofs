module

public import PaperMath.Common.BridgeOffsetMatrix

/-! D.2 and D.3 in ambient dimension 4+n, with unchanged root bounds and the exact false-proposal mass. -/
@[expose] public section
namespace PaperMath.Bridge.Delayed
noncomputable section
open scoped Classical
open GeometricStageExecution OffsetExample


variable {n : ℕ}

def cell (n : ℕ) (ell a : ZMod 2) :
    Set (Block (stage (n := n)) 1 → ZMod 2) :=
  coordinateEquiv (middle n) '' decode ell a

theorem middle_word (x : Index n → ZMod 2) :
    currentRestriction stage 1 x = coordinateEquiv (middle n) (x ∘ slot) := by
  funext i
  obtain ⟨k,rfl⟩ := (middle n).surjective i
  rw [coordinateEquiv_apply,Equiv.symm_apply_apply]
  rfl

/-- Removing the previously submitted coordinate from the record
recovers the stated constraint in the embedded block. -/
theorem appendix_D23 (x : Index n → ZMod 2) :
    let t := (matrix n).mulVec x
    let a := knownPrefix stage x 1 start
    let z := x ∘ slot
    t = projection z + ![a,a] ∧
    currentRestriction stage 1 x ∈ cell n (encode t) a ∧
    cell n (encode t) a =
      coordinateEquiv (middle n) '' (projection ⁻¹'
        ((fun u => u + ![a,a]) '' {u : BinaryWord 2 | encode u = encode t})) := by
  intro t a z
  have he : t = record a z := matrix_eq x
  refine ⟨he.trans (record_formula a z),?_,?_⟩
  · rw [middle_word,he]
    exact Set.mem_image_of_mem _ (true_word_mem a z)
  · unfold cell
    congr 1
    ext v
    change encode (record a v) = encode t ↔
      ∃ u, encode u = encode t ∧ u + ![a,a] = projection v
    rw [record_formula]
    have hz (u : BinaryWord 2) : u + ![a,a] + ![a,a] = u := by
      rw [add_assoc]
      have h : ![a,a] + ![a,a] = (0 : BinaryWord 2) := by
        have : ∀ b : ZMod 2, ![b,b] + ![b,b] = (0 : BinaryWord 2) := by decide
        exact this a
      rw [h,add_zero]
    exact ⟨fun h => ⟨_,h,hz _⟩, by rintro ⟨u,hu,he'⟩; rw [← he',hz,hu]⟩

theorem root_bound (ell a : ZMod 2) (z : BinaryWord 3) (hz : z ∈ decode ell a) :
    tau (coordinateEquiv (middle n) z) (cell n ell a) ≤ 3 :=
  (tau_coordinateEquiv (middle n) z (decode ell a)).le.trans (decoded_tau_le_three ell a z hz)

theorem wrong_cost (n : ℕ) :
    tau (coordinateEquiv (middle n) ![0,1,1]) (cell n 0 1) = 2 :=
  (tau_coordinateEquiv (middle n) _ _).trans concrete_tau

end
end PaperMath.Bridge.Delayed
