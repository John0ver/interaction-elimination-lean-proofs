module

public import PaperMath.Common.SensorPrimitive
public import PaperMath.Common.SensorLower

/-! Proposition N.1 on the actual transcript classes, including both sides of (N.10). The direct lower bound does not require a separate presentation of the simulated policy. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation Transcript.Protocol Fees LocalParity MeasureTheory
variable {ι ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m} {f : Profile ι}

variable {U : Menu W s}

theorem Model.budget (P : Model U f) (hs : 1 ≤ s) (b : Bool) :
    (P.C b).Budget W.w W.γ (s * worst f) :=
  (P.C b).budget_of_bill W.wpos W.γpos hs (P.arity b) (P.integrable b)
    fun x => (P.actual b x).le.trans (le_worst f x b)

theorem divide_loss {D T : ℝ} (hs : 1 ≤ s) (hD : (s:ℝ) ≤ D) (ht : 0 ≤ T)
    (h : small * W.γ * T ≤ s * worst f) :
    small * W.γ / D * T ≤ worst f := by
  have hpos : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s from hs)
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg small_pos.le W.γpos.le) ht)
    hpos hD).trans ((div_le_iff₀' hpos).mpr h)

/-- This argument also gives the stronger choice D = s. -/
theorem compare (U : Menu W s) (hs : 1 ≤ s) (hp : W.Matched) (hr : W.Regime)
    {D : ℝ} (hD : (s:ℝ) ≤ D) :
    let S := classes U
    (small * W.γ / D * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧
      S.pre ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ / D * W.psi ≤ S.lin ∧ S.lin ≤ D2.feeConstant * W.γ * W.psi) ∧
    S.pre ≤ S.lin := by
  obtain ⟨⟨f,hf,hu⟩,⟨g,hg,hv⟩⟩ := Bridge.witnesses W hp hr
  apply (classes U).compare _ _ (Primitive.initial U hs hf) (Primitive.linear U hs hg) hu hv
  · rintro a ⟨P⟩
    apply divide_loss hs hD W.phi_pos.le
    exact (P.C false).ongoing_lower (P.matrix false) (P.stage false) hp.1 hr
      (P.reliable false) (P.budget hs false)
  · rintro a ⟨P,⟨Q⟩⟩
    let _ := Q.finite
    apply divide_loss hs hD W.psi_pos.le
    exact (P.C false).linear_lower (P.matrix false) (P.stage false) hp.1 hr
      (P.reliable false) (P.budget hs false) Q.S Q.legal (Q.labels false) (Q.code false)

theorem appendix_N1 (U : Menu W s) (hs : 1 ≤ s) (hp : W.Matched) (hr : W.Regime) :
    let S := classes U
    (small * W.γ / overhead s * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧
      S.pre ≤ D2.feeConstant * W.γ * W.phi) ∧
    (small * W.γ / overhead s * W.psi ≤ S.lin ∧
      S.lin ≤ D2.feeConstant * W.γ * W.psi) ∧ S.pre ≤ S.lin :=
  compare U hs hp hr (arity_le_overhead hs)

end
end PaperMath.Sensors
