module

public import PaperMath.Common.BridgeLimit
public import PaperMath.Common.BridgeCell
public import PaperMath.Common.CellObservationCap

/-! C.2 in the transcript model. The same policy attains the risk bound, expected charge and deterministic observation bound. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol C2 FiniteCellExecution
variable {ι : Type*} [Fintype ι]

theorem Program.cap_floor {κ α : Type*} (P : Program κ α) (a : α) {v : ℝ} (hv : 0 ≤ v) :
    (P.limited a ⌊v⌋₊).Cap v :=
  fun i => (P.cap_limited a _ i).trans (Nat.floor_le hv)

theorem Program.cap_pure {κ α : Type*} (a : α) {v : ℝ} (hv : 0 ≤ v) :
    (Program.pure (ι := κ) a).Cap v := by
  intro _
  change ((0:ℕ):ℝ) ≤ v
  simpa using hv

theorem limited_cell (D : Set (ι → ZMod 2))
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hr : 1 ≤ Fintype.card ι) (hrR : Fintype.card ι ≤ R) {δ t : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / δ))
    (htau : ∀ z ∈ D, tau z D ≤ t) :
    ∃ P : Program ι (ι → ZMod 2),
    P.Cap (Fintype.card ι * observationRate R (Real.log (1/δ))) ∧ ∀ x ∈ D,
      Performs P p (observedBits x) x (δ / m)
        (callBound (Fintype.card ι) R t (Real.log (1 / δ))) := by
  let v := (Fintype.card ι:ℝ) * observationRate R (Real.log (1/δ))
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (observationRate_nonneg hR
    ((Real.log_nonneg (by simp : (1:ℝ) ≤ (R:ℝ)+1)).trans hL))
  by_cases hne : D.Nonempty
  · obtain ⟨z,hz⟩ := hne
    by_cases hsub : D.Subsingleton
    · obtain ⟨hs,_,hl⟩ := confidence_parameters hR hm hd hL
      refine ⟨Program.pure z,Program.cap_pure z hv,?_⟩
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
      let Q := Program.corrected id F n (attemptCount R) nf
      refine ⟨Q.limited 0 ⌊v⌋₊,Q.cap_floor 0 hv,?_⟩
      intro x hx
      have h := (Program.stage_gives F hp x n (attemptCount R) nf).limited 0
        (n := ⌊v⌋₊) (fun s => Nat.le_floor (concrete_charge hR hm hmR hr hrR hd hL F s))
      unfold Q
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
  · exact ⟨Program.pure 0,Program.cap_pure 0 hv,fun x hx => (hne ⟨x,hx⟩).elim⟩

end
end PaperMath.Bridge
