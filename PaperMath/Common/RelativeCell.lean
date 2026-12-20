module

public import PaperMath.Common.RelativeVisits
public import PaperMath.Common.RelativeCap

/-! A prescribed bounded weight vector is used unchanged. The verification length depends on its mass. Empty cells require no observations and singleton cells submit the only possible word. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open BSC C2 FixedMass FiniteCellExecution
universe u
variable {ι : Type u} [Fintype ι]

def cellTest (D : Set (ι → ZMod 2)) (p : ι → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hr : 1 ≤ Fintype.card ι) (hrR : Fintype.card ι ≤ R) {δ : ℝ} (hd : 0 < δ)
    (hL : Real.log ((R:ℝ)+1) ≤ Real.log (1/δ))
    (a : ι → ℝ) (ha : ∀ z ∈ D, IsCertificate z D a)
    (hc : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    {E : FiniteCellExecution D (δ / m) (callBound (Fintype.card ι) R
        (certificateMass a) (Real.log (1/δ))) //
      ∀ s, (E.calls s:ℝ) ≤ Fintype.card ι * observationRate R (Real.log (1/δ))} := by
  let t := certificateMass a
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => (hc i).1
  have ht' : t ≤ Fintype.card ι :=
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hc i).2).trans_eq (by simp)
  have hs := confidence_parameters hR hm hd hL
  have hL0 : 0 ≤ Real.log (1/δ) := (by norm_num : (0:ℝ) ≤ 2).trans hs.2.2.le
  by_cases hsub : D.Subsingleton
  · let z := if h : D.Nonempty then h.choose else 0
    refine ⟨{
      Sample := ULift.{u} Unit
      sampleFintype := inferInstance
      law := fun _ _ => 1
      output := fun _ => z
      calls := fun _ => 0
      cap := 0
      law_nonneg := fun _ _ => by norm_num
      law_sum := fun _ => by simp
      calls_cap := fun _ => by rfl
      risk := ?_
      expected_calls := ?_ },?_⟩
    · intro x hx
      have hh : D.Nonempty := ⟨x,hx⟩
      have hzx : z = x := by
        rw [show z = hh.choose from dite_eq_left hh]
        exact hsub hh.choose_spec hx
      simp only [hzx, ite_true, mul_zero, Finset.sum_const_zero]
      exact hs.1.le
    · intro x hx
      have hb : 0 ≤ callBound (Fintype.card ι) R t (Real.log (1/δ)) := by
        have hl := Real.log_nonneg (le_add_of_nonneg_left
          (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))
        unfold callBound
        positivity
      simpa only [Nat.cast_zero,mul_zero,Finset.sum_const_zero] using hb
    · intro s
      exact (Nat.cast_zero (R := ℝ)).le.trans
        (mul_nonneg (Nat.cast_nonneg _) (observationRate_nonneg hR hL0))
  · let σ := δ / (m:ℝ)
    let J := attemptCount R
    let H := verificationHeight J σ
    let n := majoritySamples ((Fintype.card ι:ℝ) + 1)
    let k := majoritySamples (4 * (Fintype.card ι:ℝ) / σ)
    have hH := verificationHeight_pos J σ
    let F : Family D p H t := Classical.choice
      (family_exists hsub p hp H hH ha (fun i => (hc i).2) rfl)
    have hcap := prescribed_cap hR hm hmR hr hrR hd hL F ht'
    refine ⟨{
      Sample := Run ι t H n J k
      sampleFintype := inferInstance
      law := fun x => runLaw id F x n J k
      output := output id D p t H n J k
      calls := calls id D p t H n J k
      cap := ⌊(Fintype.card ι:ℝ) * observationRate R (Real.log (1/δ))⌋₊
      law_nonneg := fun x => runLaw_nonneg id F hp x n J k
      law_sum := fun x => runLaw_sum id F hp x n J k
      calls_cap := fun s => Nat.le_floor (hcap s)
      risk := ?_
      expected_calls := ?_ },hcap⟩
    · intro x hx
      have hb := prescribed_stage F hp hH hr σ hs.1 hs.2.1 J x hx
      have hn := risk_numeric_bound hR hm hd hL
      exact hb.2.2.1.trans (hn.1.trans hn.2)
    · intro x hx
      have hb := prescribed_stage F hp hH hr σ hs.1 hs.2.1 J x hx
      exact hb.2.2.2.trans (fee_numeric_bound hR hm hmR hr hrR hd hL F.one_le)

end
end PaperMath.Relative
