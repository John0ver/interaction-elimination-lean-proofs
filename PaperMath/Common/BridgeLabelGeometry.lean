module

public import PaperMath.Common.BridgeLabelAverage
public import PaperMath.Common.BridgeLabelChain

/-! E.1 and E.3. Orthogonal subspaces, rank and conditional Jensen at each first differing block. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw Observation Observation.Experiment 


namespace EqualLabels

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable {κ : Type*} (S : Matrix κ ι (ZMod 2))

abbrev residual (j : Fin m) :=
  (LinearMap.ker S.mulVecLin ⊓ suffixSupport X.stage j.val).map (currentRestriction X.stage j.val)

abbrev V (j : Fin m) := orthogonal (residual X S j)

theorem residual_eq (j : Fin m) :
    residual X S j = orthogonal (stageKnowledge (rowSpace S) X.stage j.val) :=
  (A1_kernel_projection S X.stage j.val).symm

theorem V_eq (j : Fin m) :
    V X S j = stageKnowledge (rowSpace S) X.stage j.val := by
  rw [V,residual_eq,orthogonal_orthogonal]

theorem appendix_E1 [Fintype κ] (hS : rowSpace S ≤ rowSpace X.M) :
    (∀ j, V X S j ≤ stageKnowledge (rowSpace X.M) X.stage j.val) ∧
    (∑ j, (Module.finrank (ZMod 2) (V X S j):ℝ)) = (S.rank:ℝ) := by
  constructor
  · intro j
    rw [V_eq]
    exact stage_monotone X.M S X.stage hS j.val
  · refine Eq.trans ?_ (stage_dim_total S X.stage)
    apply Finset.sum_congr rfl
    intro j _
    have hh := V_eq X S j
    exact congrArg (fun U : Submodule (ZMod 2) ({i // (X.stage i).val = j.val} → ZMod 2) =>
      (Module.finrank (ZMod 2) U : ℝ)) hh

variable (C : X.Ledger) {δ w γ K : ℝ}

/-- E.3 with the unconditional means indexed on exactly the nonzero
coordinates of the projected kernel vector. -/
theorem appendix_E3 (hl : X.LabelBits S)
    (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hr : X.Reliable δ)
    (x : ι → ZMod 2) (j : Fin m) (v : {i // (X.stage i).val = j.val} → ZMod 2)
    (hv : v ∈ residual X S j) (hn : v ≠ 0) :
    let q := X.μ.real (X.G x j.val)
    let L := Real.log (1/δ)
    L/2 ≤ 3/4 * (L - Real.log (4/3)) ∧
    3/4 * (L - Real.log (4/3)) ≤ q * Real.log (q/δ) ∧
    q * Real.log (q/δ) ≤ Real.log 7 *
      ∑ i ∈ Finset.univ.filter (fun i => v i = 1), C.meanQueries x i.val := by
  intro q L
  obtain ⟨ha,hb⟩ := Residual.intermediate hd hL (X.success_mass hr x j.val (by omega))
  refine ⟨ha,hb,?_⟩
  rw [residual_eq] at hv
  obtain ⟨y,he,hprev,hlift⟩ := kernel_alternative S X.stage x j v hv
  obtain ⟨_,_,_,_,hfail,hdens,hstop,hcount⟩ := appendix_E2 X x y j S C hl hr he hprev
    (lift_nonempty X.stage j v hn x y hlift)
  have hcmp := hcount.trans (hstop.trans (hdens.trans hfail))
  have heq : Finset.univ.filter (fun i => v i = 1) = differingCoordinates 0 v := by
    ext i
    have h : ∀ a : ZMod 2, a = 1 ↔ 0 ≠ a := by decide
    simp [differingCoordinates,h]
  rw [heq,sum_lift_difference X.stage j v x y hlift (C.meanQueries x)]
  let D := Residual.changed X x y j
  have hm : Measurable (fun z => ∑ i ∈ D, C.queries x z i) :=
    Finset.measurable_sum _ fun i _ => C.measurable_count x i
  have hI := C.queries_integrable hw hg.le hK x
  have hi : Integrable (fun z => ((∑ i ∈ D, C.queries x z i : ℕ):ℝ)) X.μ := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun i _ => hI i)
  have ht : 0 < X.μ.real (X.G x j.val) := by
    linarith [small_risk hd hL,X.success_mass hr x j.val (by omega)]
  apply (log_count_lower hm _ hi.integrableOn ht hd hcmp).trans
  apply mul_le_mul_of_nonneg_left _ (Real.log_pos (by norm_num : (1:ℝ)<7)).le
  apply (setIntegral_le_integral hi (Eventually.of_forall fun _ => Nat.cast_nonneg _)).trans
  simp only [Nat.cast_sum,Ledger.meanQueries]
  exact (integral_finsetSum _ (fun i _ => hI i)).le

end EqualLabels

end
end PaperMath.Bridge
