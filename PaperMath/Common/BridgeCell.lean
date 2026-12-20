module

public import PaperMath.Common.BridgeVisit
public import PaperMath.Common.BridgeBounds

/-! C.2 as an observation policy. Empty decoded cells can use a constant answer, and a singleton needs no samples. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol C2 FiniteCellExecution
variable {ι : Type*} [Fintype ι]

theorem cell_bound_nonneg {r R : ℕ} {t L : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ L) :
    0 ≤ callBound r R t L := by
  have hlog : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  unfold callBound
  positivity

theorem cell_program (D : Set (ι → ZMod 2))
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hrR : Fintype.card ι ≤ R) {δ t : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / δ))
    (htau : ∀ z ∈ D, tau z D ≤ t) :
    ∃ P : Program ι (ι → ZMod 2), ∀ x ∈ D,
      Performs P p (observedBits x) x (δ / m)
        (callBound (Fintype.card ι) R t (Real.log (1 / δ))) := by
  by_cases hne : D.Nonempty
  · obtain ⟨z,hz⟩ := hne
    by_cases hsub : D.Subsingleton
    · obtain ⟨hs,_,hl⟩ := confidence_parameters hR hm hd hL
      refine ⟨Program.pure z,?_⟩
      intro x hx
      have he := hsub hz hx
      unfold Performs
      rw [Program.pure_eval,Program.pure_eval]
      exact ⟨by simpa [wrong,he] using hs.le, by
        simpa [calls] using cell_bound_nonneg (r := Fintype.card ι) (R := R)
          ((tau_nonneg z D).trans (htau z hz)) (by linarith : 0 ≤ Real.log (1/δ))⟩
    · have hc : ∀ y ∈ D, ∃ a : ι → ℝ, IsCertificate y D a ∧ certificateMass a ≤ t :=
        fun y hy => ⟨optimalCertificate y D,(optimalCertificate_spec y D).1,htau y hy⟩
      obtain ⟨F,_,_,_,_,hf⟩ := appendix_C2 D hsub p hp hR hm hmR hrR hd hL hc
        (w := 1) (by norm_num)
      let n := majoritySamples ((Fintype.card ι : ℝ)+1)
      let nf := majoritySamples (4*(Fintype.card ι:ℝ)/(δ/m))
      refine ⟨Program.corrected id F n (attemptCount R) nf,?_⟩
      intro x hx
      have h := Program.stage_gives F hp x n (attemptCount R) nf
      constructor
      · rw [h]
        have hs := (hf x hx).2.2.1
        refine le_trans ?_ hs
        apply Finset.sum_le_sum
        intro u _
        by_cases ha : stageOutcome D p (verificationHeight (attemptCount R) (δ/m)) n (attemptCount R) nf u = x <;>
          simp only [n,nf] at ha ⊢ <;> simp [wrong,ha]
      · rw [h]
        simpa only [calls,callBound,one_mul,mul_one] using (hf x hx).2.2.2
  · exact ⟨Program.pure 0,fun x hx => (hne ⟨x,hx⟩).elim⟩

end
end PaperMath.Bridge
