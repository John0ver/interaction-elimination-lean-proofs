module

public import PaperMath.Common.BridgeSingleBound

/-! H.18–H.20. Sum over reached stages only. Their total mass, total error and total cost all refer to the original law. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy 


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (hs : Function.Bijective X.stage) {δ : ℝ} (hr : X.Reliable δ)

include hs in
theorem narrow (j : Fin m) : stageWidth X.stage j ≤ 4 := by
  let f : {i // (X.stage i).val = j.val} → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro a b _
    exact Subtype.ext (hs.1 (Fin.ext (a.property.trans b.property.symm)))
  exact (Fintype.card_le_of_injective f hf).trans (by simp)

include hr in
theorem stage_mass (j : Fin m) :
    1 - δ ≤ ∑ x : Word ι, prior x * X.μ.real (here X j x) := by
  have ht (x : Word ι) : X.G x (m-1) ⊆ here X j x :=
    fun z hz => full_reaches X z j x hz
  calc
    1 - δ = ∑ x : Word ι, prior x * (1 - δ) := by rw [← Finset.sum_mul,prior_sum,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((X.success_mass hr x (m-1) le_rfl).trans
        (measureReal_mono (ht x))) (prior_pos x).le

include hs hr in
theorem appendix_H18 :
    (1 - δ) * Fintype.card ι ≤ (views X).real Set.univ := by
  rw [views_eq]
  have hc : Fintype.card ι = Fintype.card (Fin m) :=
    Fintype.card_congr (Equiv.ofBijective X.stage hs)
  calc
    _ = ∑ _j : Fin m, (1 - δ) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => stage_mass X hr j

variable (C : X.Ledger) {w γ K : ℝ}
  (hend : terminates X C) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)

include hs hr hend hw hg hK

theorem appendix_H19 :
    (∫ v, (realized X (narrow X hs) v).error ∂views X) ≤ δ ∧
    (∫ v, expected X .queries v ∂views X) = queries X C :=
  ⟨error_bound X (narrow X hs) hr,all_queries X C hend hw hg hK⟩

theorem average_charge (hM : X.M = 0) (hd : 0 < δ) (hp : 0 < (views X).real Set.univ) :
    (views X).real Set.univ / (4*Real.log 7) *
      Real.log ((views X).real Set.univ/(4*δ)) ≤ queries X C := by
  obtain ⟨he,hn⟩ := appendix_H19 X hs hr C hend hw hg hK
  obtain ⟨hf,hint,_⟩ := full_expectation X .queries C hend hw hg hK
  rw [← hn]
  apply Reached.appendix_H20 _ _ (error_int X (narrow X hs)) hint hd hp he
  filter_upwards [hf] with v hv
  obtain ⟨i,hi⟩ := hs.2 v.2.1
  obtain ⟨h1,h2⟩ := appendix_H17 X v i hM hs hi (narrow X hs) hv
  exact ⟨h1,(div_le_div_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))).trans h2⟩
end Single

end
end PaperMath.Bridge
