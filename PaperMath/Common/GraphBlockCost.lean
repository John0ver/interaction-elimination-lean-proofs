module

public import PaperMath.Common.GraphBlockPrices
public import PaperMath.Common.GraphCombine
public import PaperMath.Common.GraphLesson
public import PaperMath.Common.GraphCost

/-! L.23. Joint bit count, certificate bound, calibration majority, per-path cap and actual risk. All blocks use the same total-width confidence. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution
open Calibration (N)
variable {m : ℕ} {γ : ℝ} (F : Family m r) (P : F.Checks)

def Family.bits := ∑ j, (P j).bits
def Family.load := 1 + ∑ j, (r:ℝ) / F.girth j

theorem Family.size_eq : LinearStageExecution.size (F.checked P).spaces = (F.bits P:ℝ) := by
  rw [LinearStageExecution.size,System.dim_sum]
  rfl

theorem Family.bits_bound : F.bits P ≤ m * (4*BCH.ell r^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => (F.high j).size (P j)
  simpa [Family.bits] using h

theorem Family.bits_charge : (F.bits P:ℝ) ≤ (m:ℝ) * (unitCost r / 900) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => (F.high j).bits_unit (P j)
  simpa [Family.bits] using h

theorem Family.load_le : F.load ≤ 1+(m:ℝ)*(32*unitCost r) := by
  have h (j : Fin m) : (r:ℝ)/F.girth j ≤ 32*unitCost r := by
    rw [unitCost,← mul_div_assoc]
    exact (F.high j).ratio
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact add_le_add le_rfl hs

theorem Family.checked_mass : LinearStageExecution.mass (F.checked P).spaces ≤ F.load := by
  rw [System.mass]
  apply add_le_add le_rfl
  exact Finset.sum_le_sum fun j _ => (P j).distance.upper (F.high j).gpos

theorem Family.size_mass : (F.bits P:ℝ) + F.load ≤ 4*(16*calibrated m r) := by
  have hu : 0 ≤ (m:ℝ)*unitCost r :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (unit_one F.pos))
  unfold calibrated
  linarith only [hu,F.bits_charge P,F.load_le]

theorem Family.objective : (∑ j, linearObjective ((F.checked P).spaces j)) ≤
    4*(16*calibrated m r) := by
  rw [← cost_split,F.size_eq]
  exact (add_le_add le_rfl (F.checked_mass P)).trans (F.size_mass P)

theorem Family.plan (hγ : 0 < γ) :
    let W := F.job hγ
    ∃ A : W.Scheme (F.checked P).spaces, A.lesson = (F.checked P).lesson (F.legal P) ∧
      A.Votes 0 ∧ W.Performance A (16*calibrated m r) := by
  exact (F.job hγ).with_vote (by linarith [(calibrated_compare m F.pos).1]) (F.access hγ)
    (F.checked P).spaces ((F.checked P).lesson (F.legal P)) 0 Calibration.first_width
    (F.checked P).zero (F.objective P)





theorem Family.lower (hγ : 0 < γ) (f : Profile (World m r)) (b : Bool)
    (T : (F.job hγ).Presentation f b) :
    lowerCoeff * γ * fullScale m r ≤ worst f := by
  obtain ⟨_,hl,hu⟩ := calibrated_compare m F.pos
  apply (compare_units hγ hl hu).1.trans
  have ht := transcript_lower T (F.log hγ)
  change γ * price (N m r) * L (N m r) / (2*Real.log 7) *
    workflowTker F.record.records (time m r) ≤ _ at ht
  rw [F.total_residual,mul_assoc γ,price_eq F.total_pos] at ht
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h7 := Real.log_pos (by norm_num : (1:ℝ) < 7)
  have ha := mul_le_mul_of_nonneg_left F.scale_bounds.1
    (show 0 ≤ γ * Real.log 2 / (2*Real.log 7) by positivity)
  exact (le_of_eq (by ring)).trans (ha.trans ht)

theorem Family.fee (hγ : 0 < γ) (P : F.Checks)
    (A : (F.job hγ).Scheme (F.checked P).spaces) (x : World m r → ZMod 2) :
    A.meanFee (γ * price (N m r)) γ x ≤ charge (N m r) γ (F.bits P) F.load (Calibration.P m r) ∧
    charge (N m r) γ (F.bits P) F.load (Calibration.P m r) ≤ upperCoeff * γ * calibrated m r := by
  have hw := mul_pos hγ (price_pos F.total_pos)
  have ht := F.access hγ
  have hp : Calibration.P m r ≤ 64 * L (N m r) * (16*calibrated m r) := by
    have h' := ht.2.2
    change RankSums.P (stageWidth (time m r)) ≤ _ at h'
    rw [Calibration.acq] at h'
    exact h'
  constructor
  · have hr : 1 ≤ Fintype.card (World m r) := by rw [Calibration.card]; exact F.total_pos
    have ha := A.appendix_F29 hr hw.le γ x
    change A.meanFee (γ * price (N m r)) γ x ≤
      γ * LinearStageExecution.size (F.checked P).spaces + γ * price (N m r) *
      ((2^34:ℝ) * (L (N m r) * LinearStageExecution.mass (F.checked P).spaces +
        RankSums.P (stageWidth (time m r)) + L (N m r) / (Fintype.card (World m r):ℝ)^2)) at ha
    rw [F.size_eq,Calibration.acq,Calibration.card] at ha
    apply ha.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hw.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add _ le_rfl
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_left (F.checked_mass P) (L_pos F.total_pos).le
  · exact charge_bound F.total_pos hγ (Nat.cast_nonneg _)
      ((mass_nonneg _).trans (F.checked_mass P)) (calibrated_compare m F.pos).1
      (F.size_mass P) hp

theorem Family.upper (hγ : 0 < γ) (P : F.Checks)
    (A : (F.job hγ).Scheme (F.checked P).spaces) :
    worst ((F.job hγ).schemeProfile A) ≤ upperCoeff * γ * fullScale m r := by
  apply (worst_le _).mpr
  intro x _
  obtain ⟨_,hl,hu⟩ := calibrated_compare m F.pos
  obtain ⟨h1,h2⟩ := F.fee hγ P A x
  exact h1.trans (h2.trans (compare_units hγ hl hu).2)

end
end PaperMath.Graph
