module

public import PaperMath.Common.BridgeFull
public import PaperMath.Appendix.G1
public import PaperMath.Appendix.GPowerConstruction

/-! J.1–J.3. Numerical geometry, a common prior for both acquisition bounds, and the geometric converse under its local hypothesis. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation 
variable {R t h : ℕ} {ρ : Type*}

namespace Full
theorem appendix_J1_geometry (hr : 16 ≤ R) :
    1 ≤ fullF R ∧ fullF R ≤ G R ∧ G R ≤ R ∧
    G R ≤ 4 * Real.sqrt ((R:ℝ) * Real.logb 2 ((R:ℝ)+1)) ∧
    (1/128:ℝ) * Real.sqrt ((R:ℝ) * Real.logb 2 ((R:ℝ)+1)) ≤ G R := by
  refine ⟨(Acquisition.geometry (show 1 ≤ R by omega)).1,
    geometricF_le_geometricG _,?_,?_,?_⟩
  · simpa [G] using geometricG_le_card (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))
  · exact (geometricG_complete_upper R).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (Real.sqrt_nonneg _))
  · simpa [G] using geometricG_packing_lower (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))

variable {W : Workflow (Fin R) ρ 1} {f : Profile (Fin R)} (P : Model W f) (b : Bool)

/-- The two inequalities and the price constraint use exactly
the same uniform average and fixed independent bit. -/
theorem appendix_J2_means (he : W.δ ≤ 1/8) :
    let c := (P.C b).uniformPaid
    let n := (P.C b).uniformReads
    (R:ℝ)/4 ≤ c+n ∧ Advice.target R c ≤ 16*n+1 ∧ W.γ*c + W.w*n ≤ worst f := by
  have hc := ((P.view b).acquisition he).1
  rw [Fintype.card_fin,Experiment.Ledger.meanCount,Finset.sum_add_distrib,add_div] at hc
  obtain ⟨ht,hfee⟩ := (P.view b).advice he
  rw [Fintype.card_fin] at ht
  exact ⟨hc,ht,hfee⟩

include P in
theorem appendix_J3_geometric (hm : rowSpace W.M = ⊤) (hp : W.γ/2 ≤ W.w * W.L)
    (hL : max (Real.log ((R:ℝ)+1)) (fullF R) ≤ W.L) :
    W.γ * fullF R / 2^14 ≤ worst f :=
  (P.view false).appendix_J3 hm hp (le_trans (le_max_right _ _) hL)
end Full

end
end PaperMath.Bridge
