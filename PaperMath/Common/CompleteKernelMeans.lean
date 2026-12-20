module

public import PaperMath.Common.CompleteMass

/-! J.38–J.41. The kernel certificate and the normally completed part of communication on a single uniform prior. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open scoped Classical
open MeasureTheory
variable {ι ρ κ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger) (S : Matrix κ ι (ZMod 2))
  {w γ K δ : ℝ}

theorem appendix_J39_chain (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ)
    (x v : ι → ZMod 2) (hv : v ∈ LinearMap.ker S.mulVecLin) (hn : v ≠ 0) :
    let q := X.μ.real (X.G x 0)
    let L := Real.log (1/δ)
    1-δ ≤ q ∧ 7/8 ≤ q ∧ L/2 ≤ 7/8 * (L-Real.log (8/7)) ∧
    7/8 * (L-Real.log (8/7)) ≤ q * Real.log (q/δ) ∧
    q * Real.log (q/δ) ≤ Real.log 7 * ∑ i ∈ differingCoordinates 0 v, C.meanQueries x i := by
  intro q L
  have hq : 1-δ ≤ q := X.success_mass hrisk x 0 le_rfl
  obtain ⟨h₁,h₂⟩ := confidence_eighth hd he hq
  exact ⟨hq,by linarith,h₁,h₂,(C.appendix_J39 S hS hw hg hK hd he hrisk x v hv hn).2⟩

theorem kernel_means (hS : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    let τ := tau 0 (LinearMap.ker S.mulVecLin : Set (ι → ZMod 2))
    let a := Real.log (1/δ) / (2*Real.log 7)
    (∀ x, a * τ ≤ ∑ i, C.meanQueries x i) ∧ a * τ ≤ C.uniformReads := by
  intro τ a
  have hL : 0 < Real.log (1/δ) := by linarith [Acquisition.log_eight hd he]
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hl (x) : a * τ ≤ ∑ i, C.meanQueries x i := by
    have h := tau_le_certificate (C.label_certificate S hS hw hg hK hd he hrisk x)
    rw [certificateMass,← Finset.mul_sum,div_mul_eq_mul_div,le_div_iff₀ hL,
      orthogonal_rowSpace] at h
    rw [show a = Real.log (1/δ)/(2*Real.log 7) from rfl,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    unfold τ
    linarith only [h]
  refine ⟨hl,?_⟩
  rw [uniformReads,le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hl x)

/-- The two lower bounds concern the very same world prior. Even
charging only normally completed words suffices. -/
theorem appendix_J41_means (hS : X.LabelBits S) (D : InitialEncoding C S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    let c := ∫ z, C.normalCost S D z ∂X.μ
    let τ := tau 0 (LinearMap.ker S.mulVecLin : Set (ι → ZMod 2))
    let u := Real.log (1/δ)/(2*Real.log 7) * τ
    γ*((S.rank:ℝ)/2) + w*u ≤ γ*c + w*C.uniformReads ∧
    γ*c + w*C.uniformReads ≤ γ*C.uniformPaid + w*C.uniformReads ∧
    γ*C.uniformPaid + w*C.uniformReads ≤ K := by
  intro c τ u
  obtain ⟨_,_,_,_,hb,hc⟩ := C.appendix_J40_mass S D hw hg hK he hrisk
  have hu := (C.kernel_means S hS hw hg hK hd he hrisk).2
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hb hg.le) (mul_le_mul_of_nonneg_left hu hw.le),
    add_le_add (mul_le_mul_of_nonneg_left hc hg.le) le_rfl,C.uniform_fee hw hg hK⟩

end
end PaperMath.Observation.Experiment.Ledger
