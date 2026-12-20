module

public import PaperMath.Common.BridgeExamples
public import PaperMath.Common.RelativeComparison
public import PaperMath.Appendix.FDeployment

/-! Actual linear witnesses for calibration and masked relative checks. The first construction uses every chosen lifted label and the second sends the original relative syndromes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson
variable {r m : ℕ}

open Calibration Calibration.Reveal in
theorem deployment {γ : ℝ} (B : BCH.Setup m r γ) (hr : 64 ≤ r)
    (P : Mask m r (h r)) (D : (work B P).Lifts) :
    let W := work B P
    let S := classes W
    small * γ * target m r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ 2 * constant * γ * target m r := by
  let W := work B P
  have ht := target_pos m r
  have hb : W.psi ≤ 5 * target m r := (geometry B hr P).2.2.2.2
  have ha : W.Access (2 * target m r) :=
    W.access_of_regime (matched B P) (regime B hr P) (by linarith)
  have hc : (∑ j, linearObjective (W.checkFamily D j)) ≤ 4 * (2 * target m r) := by
    apply (W.checkFamily_cost D).trans
    rw [show W.d = target m r from d B hr P]
    have hu : W.uSum ≤ target m r := (U_bounds B P).1
    linarith
  obtain ⟨E,A,hA,hf⟩ := fixed_member W ha (by linarith) _ (W.checkFamily_legal D) hc
  exact bounds (fun q => Calibration.Reveal.lower B hr P q false) hA.member
    (hf.trans_eq (by change constant * γ * (2 * target m r) = _; ring))

open Relative in
theorem relative (m : ℕ) (hr : 16 ≤ r+1) (C : BCH.Code r) (B : BCH.Code (r+1)) :
    let W := job m hr
    let S := classes W
    small * (((m+1:ℕ):ℝ) * Real.sqrt (r+1:ℕ) / 4) ≤ small * W.phi ∧
    small * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    W.uSum / 1024 ≤ S.lin ∧ S.lin ≤ 2 * constant * W.uSum ∧
    ∃ A : Strategy W (Rows W (V C B m) → ZMod 2),
      Taught W (lesson C B m) A ∧ worst A.fees ≤ 2048 * constant * S.lin := by
  let W := job m hr
  let S := classes W
  obtain ⟨A,hA,hf⟩ := taught_access W (lesson C B m) (by linarith only [W.one_le_uSum])
    (access m hr) (charge C B m hr)
  rw [show W.γ = 1 from rfl,mul_one] at hf
  have ha (f) (hq : f ∈ S.ongoing) : small * W.phi ≤ worst f :=
    (interactive m hr f false ((presented W).ongoing _ hq).some).2
  have hl (f) (hq : f ∈ S.linear) : W.uSum / 1024 ≤ worst f :=
    linear m hr f false ((presented W).linear _ hq).some
  have hne : S.linear.Nonempty := ⟨_,hA.member⟩
  obtain ⟨h1,h2⟩ := S.equation_22 ha hne
  have hmin := Fees.lower hne hl
  refine ⟨mul_le_mul_of_nonneg_left (phi_lower m hr) small_pos.le,
    Fees.lower (hne.mono (S.linear_initial.trans S.initial_ongoing)) ha,h1,h2,
    hmin,(Fees.upper hl hA.member).trans (hf.trans_eq (by ring)),A,hA,?_⟩
  linarith only [hf,mul_le_mul_of_nonneg_left hmin constant_pos.le]

end
end PaperMath.Bridge
