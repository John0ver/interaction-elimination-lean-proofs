module

public import PaperMath.Common.BridgeBeforeComparison

/-! B.1–B.3. Conditional Jensen for the original ledger, at every input. The positive fee follows from the two stopped simulations. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment


namespace Before

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (x y : ι → ZMod 2)

variable (C : X.Ledger) {w γ K δ : ℝ}

theorem budget_event (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hr : X.Reliable δ)
    (hm : 0 < m) (hs : K < γ/4) :
    1/2 ≤ 1 - δ - K/γ ∧ 1 - δ - K/γ ≤ X.μ.real (E₀ X x) := by
  have hs' : K/γ < 1/4 := (div_lt_iff₀ hg).mpr (by linarith)
  exact ⟨by linarith [small_risk hd hL],C.first_mass hw hg hK hr x hm⟩

theorem actual_discount (hr : X.Reliable δ) (i : ι) (hi : (X.stage i).val = 0) :
    (∫ z in E₀ X x, (1/7:ℝ) ^ C.queries x z i ∂X.μ) ≤ δ := by
  let q := fun k => if k = i then x k + 1 else x k
  have hne : x i ≠ q i := by simp [q]
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃⟩ :=
    Before.appendix_B2 X x q C i hi hne (fun k hk => by simp [q,hk])
  exact h₃.trans (h₂.trans (h₁.trans (hr q)))

theorem appendix_B3 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hr : X.Reliable δ)
    (hp : γ/2 ≤ w * Real.log (1/δ)) (i : ι) (hi : (X.stage i).val = 0)
    (hs : K < γ/4) :
    let q := X.μ.real (E₀ X x)
    1/2 ≤ q ∧
    q * Real.exp (-(Real.log 7) * ((∫ z in E₀ X x, (C.queries x z i : ℝ) ∂X.μ) / q)) ≤ δ ∧
    γ / (8 * Real.log 7) ≤ w * Real.log (1/δ) / (4 * Real.log 7) ∧
    w * Real.log (1/δ) / (4 * Real.log 7) ≤ K := by
  obtain ⟨h₁,h₂⟩ := budget_event X x C hw hg hK hd hL hr
    (Nat.zero_lt_of_lt (X.stage i).isLt) hs
  have hq := h₁.trans h₂
  have hq0 : 0 < X.μ.real (E₀ X x) := by linarith
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h := actual_discount X x C hr i hi
  have hm : Measurable (fun z => C.queries x z i) := C.measurable_count x i
  have hI := C.queries_integrable hw hg.le hK x i
  refine ⟨hq,(conditional_jensen hm _ hI.integrableOn hq0).trans h,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hp h7.le]
  · have ht := (half_log_count hd hL hq).trans
      (log_count_lower hm _ hI.integrableOn hq0 hd h)
    have ht' : Real.log (1/δ) / 4 ≤ Real.log 7 * C.meanQueries x i :=
      ht.trans (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hI (Eventually.of_forall fun _ => Nat.cast_nonneg _)) h7.le)
    have hc := (Finset.single_le_sum (f := C.meanQueries x)
      (fun k _ => C.meanQueries_nonneg x k) (Finset.mem_univ i)).trans
        (C.meanQueries_le hw hg hK x)
    rw [le_div_iff₀ hw] at hc
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc h7.le,mul_le_mul_of_nonneg_left ht' hw.le]

end Before

end
end PaperMath.Bridge
