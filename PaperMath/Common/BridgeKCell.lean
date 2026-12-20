module

public import PaperMath.Common.BridgeKSampling
public import PaperMath.Common.BridgeLimitedCell

/-! K.2. Actual stage risk and fee with the same rational kernel certificate across all translations. This keeps the retry and fallback terms of C.2. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol C2 FiniteCellExecution


namespace ResidualLesson
variable {ι : Type*} [Fintype ι]

/-- Use the prescribed vector in the actual verification rule. When
the cell is a singleton, answer its only member without a read. -/
def Uses (D : Set (ι → ZMod 2)) (p a : ι → ℝ) (i₀ : ι) (R m : ℕ) (δ : ℝ)
    (P : Program ι (ι → ZMod 2)) : Prop :=
  let v := (Fintype.card ι:ℝ) * observationRate R (Real.log (1/δ))
  let n := majoritySamples ((Fintype.card ι : ℝ)+1)
  let nf := majoritySamples (4*(Fintype.card ι:ℝ)/(δ/m))
  (D.Subsingleton ∧ ∃ z, P = Program.pure z ∧ ∀ x ∈ D, z = x) ∨
  (¬ D.Subsingleton ∧ 1 ≤ certificateMass a ∧ certificateMass a ≤ (Fintype.card ι:ℝ) ∧
    ∃ F : VerifierFamily D p (verificationHeight (attemptCount R) (δ/m)),
      (∀ z, F.q z = rounded a i₀) ∧
      P = (Program.corrected id F n (attemptCount R) nf).limited 0 ⌊v⌋₊)

theorem cell (D : Set (ι → ZMod 2))
    (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hr : 1 ≤ Fintype.card ι) (hrR : Fintype.card ι ≤ R) {δ : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / δ))
    (a : ι → ℝ) (i₀ : ι)
    (ha : ∀ z ∈ D, IsCertificate z D a ∧ (∀ i, a i ≤ 1) ∧ certificateMass a = tau z D) :
    ∃ P : Program ι (ι → ZMod 2),
    Uses D p a i₀ R m δ P ∧
    P.Cap (Fintype.card ι * observationRate R (Real.log (1/δ))) ∧ ∀ x ∈ D,
      Performs P p (observedBits x) x (δ / m)
        (callBound (Fintype.card ι) R (certificateMass a) (Real.log (1 / δ))) := by
  let v := (Fintype.card ι:ℝ) * observationRate R (Real.log (1/δ))
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (observationRate_nonneg hR
    ((Real.log_nonneg (by simp : (1:ℝ) ≤ (R:ℝ)+1)).trans hL))
  by_cases hne : D.Nonempty
  · obtain ⟨z,hz⟩ := hne
    by_cases hsub : D.Subsingleton
    · obtain ⟨hs,_,hl⟩ := confidence_parameters hR hm hd hL
      refine ⟨Program.pure z,Or.inl ⟨hsub,z,rfl,fun _ hx => hsub hz hx⟩,Program.cap_pure z hv,?_⟩
      intro x hx
      have he := hsub hz hx
      unfold Performs
      rw [Program.pure_eval,Program.pure_eval]
      exact ⟨by simpa [wrong,he] using hs.le, by
        simpa [calls] using cell_bound_nonneg (r := Fintype.card ι) (R := R)
          ((tau_nonneg z D).trans_eq (ha z hz).2.2.symm) (by linarith : 0 ≤ Real.log (1/δ))⟩
    · have hH := verificationHeight_pos (attemptCount R) (δ/m)
      obtain ⟨ht,ht',F,hF⟩ := fixed_law hsub a i₀ ha p hp _ hH
      have htau : ∀ y ∈ D, tau y D ≤ certificateMass a := fun y hy => (ha y hy).2.2.ge
      obtain ⟨hs,hs',_⟩ := confidence_parameters hR hm hd hL
      let n := majoritySamples ((Fintype.card ι : ℝ)+1)
      let nf := majoritySamples (4*(Fintype.card ι:ℝ)/(δ/m))
      let Q := Program.corrected id F n (attemptCount R) nf
      refine ⟨Q.limited 0 ⌊v⌋₊,Or.inr ⟨hsub,ht,ht',F,hF,rfl⟩,Q.cap_floor 0 hv,?_⟩
      intro x hx
      have h := (Program.stage_gives F hp x n (attemptCount R) nf).limited 0
        (n := ⌊v⌋₊) (fun s => Nat.le_floor (concrete_charge hR hm hmR hr hrR hd hL F s))
      have hb := stage_bounds F hp hH hr ht htau _ hs hs' (attemptCount R) x hx
      unfold Q
      constructor
      · rw [h]
        have hnum := risk_numeric_bound hR hm hd hL
        refine le_trans ?_ (hb.2.2.1.trans (hnum.1.trans hnum.2))
        apply Finset.sum_le_sum
        intro u _
        by_cases ha : stageOutcome D p (verificationHeight (attemptCount R) (δ/m)) n (attemptCount R) nf u = x <;>
          simp only [n,nf] at ha ⊢ <;> simp [wrong,ha]
      · rw [h]
        exact hb.2.2.2.trans (fee_numeric_bound hR hm hmR hr hrR hd hL ht)
  · exact ⟨Program.pure 0,Or.inl ⟨fun _ hx _ _ => (hne ⟨_,hx⟩).elim,
      0,rfl,fun _ hx => (hne ⟨_,hx⟩).elim⟩,Program.cap_pure 0 hv,fun x hx => (hne ⟨x,hx⟩).elim⟩

end ResidualLesson

end
end PaperMath.Bridge
