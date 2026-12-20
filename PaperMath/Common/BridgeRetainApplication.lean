module

public import PaperMath.Common.BridgeRetainLaw
public import PaperMath.Common.BridgeKept

/-! M.4. Realized fees and the exact split of the small-kernel branch inherited from B.3. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open MeasureTheory Filter RetainedAccounting FiniteConditioning Observation Observation.Experiment SignatureCounting Interactive


namespace Retention

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

namespace Application

variable {δ w γ K : ℝ} (C : X.Ledger)

/-- The retained mass and the mean in M.4 on precisely the event
defined by the actual paid charge, success and the probability cutoff. -/
theorem appendix_M4 (hm : 0 < m) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (ℓ : ℕ) :
    let g := eventMass (X.retained ℓ)
    let B := retainedCallMean (X.retained ℓ) (X.n ℓ)
    g = (∑ x, X.μ.real (Selection.actual X x ℓ C)) / (2:ℝ)^Fintype.card ι ∧
    B = X.labelledCharge ℓ ∧
    X.labelledCharge ℓ =
      ((∑ x, ∫ z in Selection.actual X x ℓ C, ∑ i, (C.queries x z i : ℝ) ∂X.μ) /
        (2:ℝ)^Fintype.card ι) / g ∧ B ≤ K/(g*w) := by
  intro g B
  obtain ⟨h,hb⟩ := Selection.appendix_B29 X ℓ C hm hw hg hK
  rw [prior_size] at h
  exact ⟨by rw [← prior_size]; exact Selection.uniform_mass X ℓ C hm,
    X.retained_expansion ℓ,(X.retained_expansion ℓ).symm.trans h,hb⟩

/-- B.3 first disposes of the case where K already reaches its target.
On the remaining branch it obtains the threshold used immediately before M.4. -/
theorem branches (hr : ∀ j, 1 ≤ stageWidth X.stage j) (hR : 16 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K) (hd : 0 < δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ))
    (hΦ : workflowPhi X.M X.stage ≤ Real.log (1/δ) + 2 * workflowTker X.M X.stage)
    (ht : workflowTker X.M X.stage < workflowPhi X.M X.stage / 4) :
    let ℓ := cutoff (K/γ)
    let M := countBound ℓ m
    let g := eventMass (X.retained ℓ)
    let h := height (threshold M) δ
    let B := retainedCallMean (X.retained ℓ) (X.n ℓ)
    1/2 < g ∧ Fintype.card (Short ℓ m) ≤ M ∧ B ≤ K/(g*w) ∧
      (γ * workflowPhi X.M X.stage / 2^14 ≤ K ∨
        Real.log (1/δ)/(2*Real.log 7) < h ∧
        B/h ≤ 8 * Real.log 7 * (K/γ) ∧
        workflowPhi X.M X.stage ≤ 4 * (Real.logb 2 M + Real.logb 2 (1/g) + B/h)) := by
  intro ℓ M g h B
  have hm := (D2.block_count_bounds X.stage hr (by omega)).1
  have h17 := log_seventeen_le hR hL
  obtain ⟨i,hi⟩ := first_index X.stage hr hm
  obtain ⟨hk₁,hk₂⟩ := C.appendix_B19 hw hg hK hd h17 hrisk hprice i hi
  have hk := hk₂.trans_le hk₁
  have hg' : 1/2 < g := (C.appendix_B21 hw hg hK hd h17 hrisk hm hk).2
  have hb : B ≤ K/(g*w) := (appendix_M4 X C hm hw hg hK ℓ).2.2.2
  refine ⟨hg',short_card ℓ m,hb,?_⟩
  by_cases hbig : γ * workflowPhi X.M X.stage / 2^14 ≤ K
  · exact Or.inl hbig
  right
  have hlo : K/γ < workflowPhi X.M X.stage / 16384 := by
    rw [div_lt_iff₀ hg]
    linarith
  have hhalf : workflowPhi X.M X.stage/2 < Real.log (1/δ) := by linarith
  obtain ⟨hlarge,he⟩ := Interactive.appendix_B25 hk hlo
  have hM : Real.log M < workflowPhi X.M X.stage / 50 :=
    Interactive.appendix_B26 (cutoff_bounds hk).1 he (blocks_le_phi X.M X.stage hr) hlarge
  obtain ⟨ha,hb',hc,hd'⟩ := appendix_B27 hM hlarge hhalf
  have hh := (appendix_B28 (bound_pos ℓ m) hd (ha.trans (hb'.trans (hc.trans hd')))).2
  have hL0 : 0 < Real.log (1/δ) := (Real.log_pos (by norm_num)).trans_le h17
  have hp := positive_height hL0 hh.le
  have hk0 : 0 ≤ K := ((div_pos_iff_of_pos_right hg).mp (by linarith : 0 < K/γ)).le
  have hf (x) := C.prefix_integrable hw hg.le hK x (m-1) le_rfl
  exact ⟨hh,retained_scaled hw hg hk0 hprice hg' hp hh.le hb,
    X.appendix_B32 hd hrisk hf ℓ hp (show 0 < g by linarith)⟩

end Application
end Retention

end
end PaperMath.Bridge
