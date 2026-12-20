module

public import PaperMath.Common.BridgeGraphThreshold

/-! L.8 and N.8. The asymptotic threshold is equivalent to the geometric fee bound for each of the three actual protocol classes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph Filter


theorem eventually_necessary (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ n g : ℕ, ∀ W : Workflow (Fin r) (Fin n) 1,
    HighGirth W.M g → W.δ ≤ 1/8 → W.Matched →
    (classes W).ad ≤ c*W.γ*unitCost r →
      (BCH.ell r:ℝ) ≤ W.L ∧ Real.log r * Real.log (Real.log r) ≤ 576*c*W.L := by
  have ht : Tendsto (fun r : ℕ => Real.log (Real.log (r:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 16,ht.eventually (eventually_gt_atTop (576*c))]
    with r hr hc
  intro n g W h he hp hu
  have hpos : 0 < Real.log r := by linarith [(Acquisition.logs hr).1]
  have h1 := (ell_natural hr).1
  have ha := hc.trans_le (Real.log_le_log hpos (h1.trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨hl,hm⟩ := necessary_infimum h he hp.1 hu ha
  exact ⟨hl,(threshold_scale hr).1.trans hm⟩

theorem below_threshold (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ n g : ℕ, ∀ W : Workflow (Fin r) (Fin n) 1,
    HighGirth W.M g → W.δ ≤ 1/8 → W.Matched →
    576*c*W.L < Real.log r * Real.log (Real.log r) →
      c*W.γ*unitCost r < (classes W).ad ∧ (classes W).ad ≤ (classes W).pre ∧
      (classes W).pre ≤ (classes W).lin ∧
      (classes W).lin ≤ 2^50 * 23360 * (classes W).ad := by
  filter_upwards [eventually_necessary c] with r hr
  intro n g W h he hp hs
  obtain ⟨hl,h1,h2,hu⟩ := cost_L46 h he hp
  refine ⟨lt_of_not_ge (fun h' => (not_lt_of_ge (hr n g W h he hp h').2) hs),h1,h2,?_⟩
  linarith only [hl,hu]

/-- Any sequence of supplied graphs with diverging widths, without
requiring a graph at every width. The proof also covers nonattainment. -/
theorem threshold_family {R N G : ℕ → ℕ}
    (W : ∀ i, Workflow (Fin (R i)) (Fin (N i)) 1)
    (hr : Tendsto R atTop atTop) (hg : ∀ i, HighGirth (W i).M (G i))
    (he : ∀ i, (W i).δ ≤ 1/8) (hp : ∀ i, (W i).Matched) :
    let ad := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      (classes (W i)).ad ≤ c*(W i).γ*unitCost (R i)
    let pre := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      (classes (W i)).pre ≤ c*(W i).γ*unitCost (R i)
    let lin := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      (classes (W i)).lin ≤ c*(W i).γ*unitCost (R i)
    let scaleBound := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      Real.log (R i) * Real.log (Real.log (R i)) ≤ c*(W i).L
    (ad ↔ scaleBound) ∧ (pre ↔ scaleBound) ∧ (lin ↔ scaleBound) := by
  intro ad pre lin scaleBound
  have a : ad → scaleBound := by
    rintro ⟨c,hc,hu⟩
    refine ⟨576*c,by positivity,?_⟩
    filter_upwards [hr.eventually (eventually_necessary c),hu] with i hi h
    exact (hi _ _ _ (hg i) (he i) (hp i) h).2
  have b : scaleBound → lin := by
    rintro ⟨c,hc,hu⟩
    let C := 1+24*c
    have hC : 1 ≤ C := by unfold C; linarith
    refine ⟨2^52*C,by positivity,?_⟩
    filter_upwards [hu] with i h
    have hl : 2 ≤ (W i).L := Acquisition.log_eight (W i).δpos (he i)
    have ht : geoThreshold (R i) ≤ C*(W i).L := by
      unfold C
      linarith only [(threshold_scale (hg i).large).2,hl,h]
    exact (geometric_infimum (hg i) (he i) (hp i) hC ht).2.2.2
  have d : lin → pre := by
    rintro ⟨c,hc,hu⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [hu] with i h
    exact (cost_L46 (hg i) (he i) (hp i)).2.2.1.trans h
  have e : pre → ad := by
    rintro ⟨c,hc,hu⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [hu] with i h
    exact (cost_L46 (hg i) (he i) (hp i)).2.1.trans h
  exact ⟨⟨a,e ∘ d ∘ b⟩,⟨a ∘ e,d ∘ b⟩,⟨a ∘ e ∘ d,b⟩⟩

end
end PaperMath.Bridge
