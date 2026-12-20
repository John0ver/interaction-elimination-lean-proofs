module

public import PaperMath.Appendix.L8
public import PaperMath.Common.GraphThreshold

/-! After L.8 and N.8. Sufficiency at the proposed threshold and a uniform eventual necessity statement. The latter applies even if the graph, the policy and parameters all vary with r. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees JIsolation Filter
variable {g : ℕ} {W : Workflow (Fin r) (Fin n) 1} {c : ℝ}

theorem geometric_sufficient (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (hl : geoThreshold r ≤ W.L) :
    (∀ f b, W.Presentation f b → W.γ*unitCost r/23360 ≤ worst f) ∧
    ∃ A : GraphLesson W g, A.act.Reliable ∧ A.act.Capped ∧ worst A.profile ≤
      2^52 * W.γ * unitCost r := by
  obtain ⟨h1,h2⟩ := unit_compare h.pos
  have h3 := threshold_suffices h.pos hl
  have h4 := (Correction.acq_floor r (Acquisition.log_eight W.δpos he)).1
  constructor
  · intro f b Z
    apply le_trans _ (lower_L46 h he hp f b Z)
    unfold targetScale
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right h4)) W.γpos.le) (by norm_num)
  · obtain ⟨A,hr,hc,_,hf⟩ := upper_L46 h he hp
    refine ⟨A,hr,hc,hf.trans ?_⟩
    unfold targetScale
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h2 h3) W.γpos.le]

theorem geometric_necessary (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched)
    {f : Profile (Fin r)} {b : Bool} (Z : W.Presentation f b)
    (hu : worst f ≤ c*W.γ*unitCost r) (ha : 576*c < Real.log ((BCH.ell r:ℝ)+1)) :
    (BCH.ell r:ℝ) ≤ W.L ∧ geoThreshold r ≤ 576*c*W.L := by
  have hl : 0 < W.L := by linarith [show 2 ≤ W.L from Acquisition.log_eight W.δpos he]
  apply threshold_required h.pos hl ha
  apply le_of_mul_le_mul_left _ W.γpos
  linarith only [(two_lower_bounds h he hp.1 Z).2,hu]

theorem geometric_eventually (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ n g : ℕ, ∀ W : Workflow (Fin r) (Fin n) 1,
    HighGirth W.M g → W.δ ≤ 1/8 → W.Matched →
    ∀ f b, W.Presentation f b → worst f ≤ c*W.γ*unitCost r →
      (BCH.ell r:ℝ) ≤ W.L ∧ Real.log r * Real.log (Real.log r) ≤ 576*c*W.L := by
  have ht : Tendsto (fun r : ℕ => Real.log (Real.log (r:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 16,ht.eventually (eventually_gt_atTop (576*c))]
    with r hr hc
  intro n g W h he hp f b Z hu
  have hpos : 0 < Real.log r := by linarith [(Acquisition.logs hr).1]
  have h1 := (ell_natural hr).1
  have ha := hc.trans_le (Real.log_le_log hpos (h1.trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨hl,hm⟩ := geometric_necessary h he hp Z hu ha
  exact ⟨hl,(threshold_scale hr).1.trans hm⟩

end
end PaperMath.Graph
