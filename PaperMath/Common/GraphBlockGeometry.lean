module

public import PaperMath.Common.GraphHidden
public import PaperMath.Common.GraphJob

/-! L.20. The initial coordinate contributes exactly one unit. Each later summand is the actual value for that block's graph, including when the graphs are different. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open LinearStageExecution
variable {m : ℕ} (T : System m r)

theorem System.mass :
    LinearStageExecution.mass T.spaces = 1 + ∑ j, Graph.mass (T.Q j) := by
  unfold LinearStageExecution.mass
  rw [Fin.sum_univ_succ,T.zero,orthogonal_bot,Submodule.top_coe,tau_univ]
  have h0 : Fintype.card (Calibration.Block r (0 : Fin (m+1))) = 1 := Calibration.first_card
  congr 1
  · exact_mod_cast h0
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.succ,Calibration.residual_reindex]
    exact row_mass (T.Q j)

theorem System.residual :
    workflowTker T.records (time m r) = 1 + ∑ j, Graph.mass (T.Q j) := by
  unfold workflowTker
  simp_rw [T.knowledge]
  exact T.mass

theorem System.phi :
    workflowPhi T.records (time m r) = 1 + ∑ j, geometricF (rowSpace (T.Q j)) := by
  unfold workflowPhi
  simp_rw [T.knowledge]
  rw [Fin.sum_univ_succ,T.zero,geometricF_bot]
  congr 1
  · exact_mod_cast (Calibration.first_card (r := r) (m := m))
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.succ,Calibration.reindex,geometricF_coordinateEquiv]

theorem System.psi :
    workflowG T.records (time m r) = 1 + ∑ j, geometricG (rowSpace (T.Q j)) := by
  unfold workflowG
  simp_rw [T.knowledge]
  rw [Fin.sum_univ_succ,T.zero,geometricG_bot]
  congr 1
  · exact_mod_cast (Calibration.first_card (r := r) (m := m))
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.succ,Calibration.reindex,geometricG_coordinateEquiv]

variable (F : Family m r)

def Family.res := 1 + ∑ j, Graph.mass (F.graph j)
def Family.phi := 1 + ∑ j, geometricF (rowSpace (F.graph j))
def Family.psi := 1 + ∑ j, geometricG (rowSpace (F.graph j))

theorem Family.total_residual : workflowTker F.record.records (time m r) = F.res := by
  rw [System.residual]
  exact congrArg (fun x : ℝ => 1+x) (Finset.sum_congr rfl fun j _ => (F.basis j).mass_eq)

theorem Family.total_phi : workflowPhi F.record.records (time m r) = F.phi := by
  rw [System.phi]
  exact congrArg (fun x : ℝ => 1+x) (Finset.sum_congr rfl fun j _ =>
    congrArg geometricF (F.basis j).span)

theorem Family.total_psi : workflowG F.record.records (time m r) = F.psi := by
  rw [System.psi]
  exact congrArg (fun x : ℝ => 1+x) (Finset.sum_congr rfl fun j _ =>
    congrArg geometricG (F.basis j).span)

theorem Family.geometry :
    F.res ≤ F.phi ∧ F.phi ≤ F.psi ∧ F.psi ≤ 1+2*∑ j, Graph.mass (F.graph j) ∧
      1+2*(∑ j, Graph.mass (F.graph j)) ≤ 2*F.res := by
  unfold Family.res Family.phi Family.psi
  refine ⟨add_le_add le_rfl (Finset.sum_le_sum fun j _ => (F.high j).geometry.1),
    add_le_add le_rfl (Finset.sum_le_sum fun j _ => (F.high j).geometry.2.1),?_,by linarith⟩
  rw [Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    (F.high j).geometry.2.2.1.trans (F.high j).geometry.2.2.2)

def calibrated (m r : ℕ) := 1 + (m:ℝ)*unitCost r
def fullScale (m r : ℕ) := 1 + (m:ℝ)*scale r

include F in
theorem Family.width : 16 ≤ r := (F.high ⟨0,F.positive⟩).large
include F in
theorem Family.pos : 1 ≤ r := (F.high ⟨0,F.positive⟩).pos

theorem Family.mass_bounds :
    1 + (m:ℝ) * (unitCost r / 20) ≤ F.res ∧
    F.res ≤ 1 + (m:ℝ) * (32 * unitCost r) := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => (F.high j).unit_mass.1
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun j _ => (F.high j).unit_mass.2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  exact ⟨add_le_add le_rfl h1,add_le_add le_rfl h2⟩

theorem Family.scale_bounds :
    calibrated m r / 20 ≤ F.res ∧ F.res ≤ 32*calibrated m r := by
  unfold calibrated
  constructor <;> linarith [F.mass_bounds.1,F.mass_bounds.2]

theorem calibrated_compare (m : ℕ) (hr : 1 ≤ r) :
    1 ≤ calibrated m r ∧ calibrated m r ≤ fullScale m r ∧
      fullScale m r ≤ 2*calibrated m r := by
  unfold calibrated fullScale
  obtain ⟨h1,h2⟩ := unit_compare hr
  have hn := Nat.cast_nonneg (α := ℝ) m
  refine ⟨le_add_of_nonneg_right (mul_nonneg hn (zero_le_one.trans (unit_one hr))),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hn),?_⟩
  linarith only [mul_le_mul_of_nonneg_left h2 hn]

end
end PaperMath.Graph
