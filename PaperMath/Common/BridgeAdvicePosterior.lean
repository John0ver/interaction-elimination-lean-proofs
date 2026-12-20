module

public import PaperMath.Common.BridgeAdvicePrefix

/-! M.3. The advice-zero posterior on two original coordinates after marginalizing any independent later part. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol BoundedBlock MExamples 


namespace Advice
variable {ι : Type*} [Fintype ι] {m : ℕ}

variable {κ : Type*} [Fintype κ] {i j : ι}
  (W : Workflow ι Unit m) (z : κ → ι → ZMod 2) (q : κ → ℝ)

omit [Fintype ι] [Fintype κ] in
theorem pair (h : i ≠ j) (x : TwoBits) (k : κ) :
    (message (extend i j x (z k) i), message (extend i j x (z k) j)) = x := by
  simp [extend,h,message_value]

omit [Fintype κ] in
theorem advice_zero (h : i ≠ j) (hr : W.M = row i j) (x : TwoBits) (k : κ) :
    W.M.mulVec (extend i j x (z k)) = 0 ↔ firstMessage x = false := by
  have e : W.M.mulVec (extend i j x (z k)) = 0 ↔
      W.M.mulVec (extend i j x (z k)) () = 0 :=
    ⟨fun H => congrFun H (),fun H => by funext u; cases u; exact H⟩
  rw [e,hr,record h]
  cases firstMessage x <;> simp [bitValue]

def restricted (i j : ι) (x : TwoBits × κ) : ℝ :=
  extendedPrior q x * if W.M.mulVec (extend i j x.1 (z x.2)) = 0 then 1 else 0

def conditioned (i j : ι) (x : TwoBits) : ℝ :=
  ∑ k, restricted W z q i j (x,k) / ∑ y, restricted W z q i j y

theorem record_mass (h : i ≠ j) (hr : W.M = row i j) (hs : ∑ k, q k = 1) :
    (∑ y, restricted W z q i j y) = 1/2 := by
  rw [Fintype.sum_prod_type,← parity_event_mass]
  apply Finset.sum_congr rfl
  intro x _
  simp only [restricted,advice_zero W z h hr,extendedPrior,← Finset.sum_mul,← Finset.mul_sum,
    hs,mul_one]

theorem marginal (h : i ≠ j) (hr : W.M = row i j) (hs : ∑ k, q k = 1) :
    conditioned W z q i j = posterior := by
  funext x
  rw [← extended_posterior_marginal q hs x]
  apply Finset.sum_congr rfl
  intro k _
  rw [extended_posterior_is_conditional q hs]
  simp only [restricted,advice_zero W z h hr]

/-- Conditioning on the actual expert record couples the distinguished
coordinates, independently of the law chosen for later coordinates. -/
theorem appendix_M3 (h : i ≠ j) (hr : W.M = row i j)
    (hq : ∀ k, 0 ≤ q k) (hs : ∑ k, q k = 1) :
    let r := conditioned W z q i j
    (∀ x, 0 ≤ extendedPrior q x) ∧ (∑ x, extendedPrior q x = 1) ∧
    (∑ y, restricted W z q i j y) = 1/2 ∧
    r (false,false) = 1/2 ∧ r (true,true) = 1/2 ∧
    r (false,true) = 0 ∧ r (true,false) = 0 ∧
    ¬ ∀ a b, r (a,b) = leftMarginal r a * rightMarginal r b := by
  intro r
  obtain ⟨h1,h2⟩ := extended_prior_is_probability q hq hs
  obtain ⟨_,h3,h4,h5,h6,_⟩ := posterior_uniform_diagonal
  have he : r = posterior := marginal W z q h hr hs
  rw [he]
  exact ⟨h1,h2,record_mass W z q h hr hs,h3,h4,h5,h6,remark_M3_conditioning_couples⟩

end Advice

end
end PaperMath.Bridge
