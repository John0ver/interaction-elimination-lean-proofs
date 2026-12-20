module

public import PaperMath.Common.ResidualChecks
public import PaperMath.Appendix.A1Matrix
public import Mathlib.Topology.Instances.Rat

/-! Rational certificates and independent row matrices, as mathematical objects.
No bit-complexity or implementation claim is made here. -/

@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Strict objective slack permits a genuine capped rational certificate.
Coordinates are approximated from above, so every original constraint survives. -/
theorem exists_rational_certificate_of_mass_lt
    {z : ι → ZMod 2} {C : Set (ι → ZMod 2)} {a : ι → ℝ}
    (ha : IsCertificate z C a) (hcap : ∀ i, a i ≤ 1) {B : ℝ}
    (hB : certificateMass a < B) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      IsCertificate z C (fun i => (q i : ℝ)) ∧
      certificateMass (fun i => (q i : ℝ)) < B := by
  let δ := (B - certificateMass a) / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hB) (by positivity)
  have hrat : ∀ i : ι, ∃ u : ℚ, a i < (u : ℝ) ∧ (u : ℝ) < a i + δ := by
    intro i
    exact exists_rat_btwn (by linarith)
  choose u hu using hrat
  let q : ι → ℚ := fun i => min (u i) 1
  have hcast (i : ι) : (q i : ℝ) = min (u i : ℝ) 1 := by simp only [q, Rat.cast_min, Rat.cast_one]
  have hmono (i : ι) : a i ≤ (q i : ℝ) := by rw [hcast]; exact le_min (hu i).1.le (hcap i)
  have hqcap (i : ι) : (q i : ℝ) ≤ 1 := by rw [hcast]; exact min_le_right _ _
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    constructor
    · exact_mod_cast (ha.1 i).trans (hmono i)
    · exact_mod_cast hqcap i
  · refine ⟨fun i => (ha.1 i).trans (hmono i), ?_⟩
    intro y hy hyz
    exact (ha.2 y hy hyz).trans (Finset.sum_le_sum (fun i _ => hmono i))
  · have hsum : certificateMass (fun i => (q i : ℝ)) ≤
        certificateMass a + (Fintype.card ι : ℝ) * δ := by
      calc
        _ ≤ ∑ i, (a i + δ) := Finset.sum_le_sum (fun i _ => by
          rw [hcast]
          exact (min_le_left _ _).trans (hu i).2.le)
        _ = _ := by simp [certificateMass, Finset.sum_add_distrib]
    have hδeq : ((Fintype.card ι : ℝ) + 1) * δ = B - certificateMass a := by
      dsimp [δ]
      field_simp
    nlinarith

/-- Every selected subspace admits a matrix with genuinely independent rows,
the same row space, and exactly its dimension as matrix rank. -/
theorem exists_independent_row_matrix (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ H : Matrix (Fin (Module.finrank (ZMod 2) V)) ι (ZMod 2),
      LinearIndependent (ZMod 2) H.row ∧ rowSpace H = V ∧ H.rank = Module.finrank (ZMod 2) V := by
  let b := Module.finBasis (ZMod 2) V
  let H : Matrix (Fin (Module.finrank (ZMod 2) V)) ι (ZMod 2) := fun j i => (b j : ι → ZMod 2) i
  have hlin : LinearIndependent (ZMod 2) H.row :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hspan : rowSpace H = V := by
    change Submodule.span (ZMod 2) (Set.range (fun j => (b j : ι → ZMod 2))) = V
    calc
      _ = (Submodule.span (ZMod 2) (Set.range b)).map V.subtype := by
        rw [Submodule.map_span]
        congr 1
        ext v
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨b j, ⟨j, rfl⟩, rfl⟩
        · rintro ⟨u, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, rfl⟩
      _ = V := by rw [b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨H, hlin, hspan, ?_⟩
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank (ZMod 2) (rowSpace H) = _
  rw [hspan]

end
end PaperMath
