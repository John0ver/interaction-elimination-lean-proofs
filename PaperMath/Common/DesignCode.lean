module

public import PaperMath.Common.DesignRatios
public import PaperMath.Common.OneBlock
public import PaperMath.Common.CorrectionCell

/-! N.3. A check matrix of rank h may contain redundant rows. A distance promise is used only on nonzero differences in the kernel. The comparator exposes h individual coordinates. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees
variable {ρ κ : Type*} {r d : ℕ}

def distanceAtLeast (H : Matrix ρ (Fin r) (ZMod 2)) (d : ℕ) : Prop :=
  ∀ x, x ≠ 0 → H.mulVec x = 0 → d ≤ (binarySupport x).card

variable {H : Matrix ρ (Fin r) (ZMod 2)}

theorem uniform_fiber (hd : 1 ≤ d) (hD : distanceAtLeast H d)
    {label : ρ → ZMod 2} {x : Fin r → ZMod 2} (hx : x ∈ Correction.cell H label) :
    IsCertificate x (Correction.cell H label) (fun _ => 1/(d:ℝ)) := by
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun _ => by positivity,?_⟩
  intro y hy hn
  have hw := hD (x-y) (sub_ne_zero.mpr (Ne.symm hn))
    (by rw [Matrix.mulVec_sub,show H.mulVec x = label from hx,show H.mulVec y = label from hy,sub_self])
  rw [Correction.sub_support] at hw
  rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,le_div_iff₀ hd0,one_mul]
  exact_mod_cast hw

theorem code_geometry [Fintype ρ] (hd : 1 ≤ d) (hD : distanceAtLeast H d) :
    tau 0 (LinearMap.ker H.mulVecLin : Set (Fin r → ZMod 2)) ≤ (r:ℝ)/d ∧
    geometricF (rowSpace H) ≤ geometricG (rowSpace H) ∧
    geometricG (rowSpace H) ≤ H.rank + (r:ℝ)/d := by
  have ha : IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (Fin r → ZMod 2))
      (fun _ => 1/(d:ℝ)) :=
    uniform_fiber hd hD (label := 0) (x := 0) (by change H.mulVec 0 = 0; simp)
  have hh := tau_le_certificate ha
  rw [show certificateMass (fun _ : Fin r => 1/(d:ℝ)) = (r:ℝ)/d by
    simp [certificateMass,div_eq_mul_inv]] at hh
  refine ⟨hh,geometricF_le_geometricG _,(geometricG_le (le_refl (rowSpace H))).trans ?_⟩
  rw [linearObjective,orthogonal_rowSpace,H.rank_eq_finrank_span_row]
  exact add_le_add le_rfl hh

theorem code_strategy [Fintype ρ] (W : Workflow (Fin r) ρ 1) (hp : W.Matched)
    (hr : W.Regime) (hd : 1 ≤ d) (hD : distanceAtLeast W.M d) :
    ∃ Q : W.Linear, worst (linearProfile Q) ≤
      D2.feeConstant * W.γ * (W.M.rank + (r:ℝ)/d) := by
  obtain ⟨_,Q,_,hQ⟩ := W.witnesses hp hr
  have hg : W.psi ≤ W.M.rank + (r:ℝ)/d :=
    (OneBlock.psi W.M W.stage).le.trans (code_geometry hd hD).2.2
  exact ⟨Q,((worst_le _).mpr hQ).trans
    (mul_le_mul_of_nonneg_left hg (mul_nonneg large_pos.le W.γpos.le))⟩

theorem coordinate_floor (W : Workflow (Fin r) ρ 1) {s : Set (Fin r)}
    (hs : rowSpace W.M = coordinateSpace s) :
    ((r - Fintype.card s : ℕ):ℝ) ≤ W.phi := by
  rw [Workflow.phi,OneBlock.phi,hs,proposition_4_2,Fintype.card_fin]
  exact le_add_of_nonneg_right (geometricF_nonneg _)

theorem equal_rank [Fintype ρ] (W : Workflow (Fin r) ρ 1)
    (E : Workflow (Fin r) κ 1) (hp : W.Matched) (hr : W.Regime)
    (hp' : E.Matched) (hr' : E.Regime) (hg : W.γ = E.γ)
    (hd : 1 ≤ d) (hD : distanceAtLeast W.M d)
    {s : Set (Fin r)} (he : rowSpace E.M = coordinateSpace s)
    (hs : Fintype.card s = W.M.rank) :
    ∃ Q : W.Linear,
      worst (linearProfile Q) ≤ D2.feeConstant * W.γ * (W.M.rank + (r:ℝ)/d) ∧
      ∀ f b, E.Presentation f b →
        small * W.γ * ((r - W.M.rank : ℕ):ℝ) ≤ worst f := by
  obtain ⟨Q,hQ⟩ := code_strategy W hp hr hd hD
  refine ⟨Q,hQ,?_⟩
  intro f b T
  have h := coordinate_floor E he
  rw [hs] at h
  rw [hg]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg small_pos.le E.γpos.le)).trans
    (T.lower hp'.1 hr')

theorem equal_rank_cost (D E : Candidate (Fin r) 1) [Fintype D.ρ]
    (hc : common D E) (hd : 1 ≤ d) (hD : distanceAtLeast D.W.M d)
    {s : Set (Fin r)} (he : rowSpace E.W.M = coordinateSpace s)
    (hs : Fintype.card s = D.W.M.rank) :
    D.S.ad ≤ D.S.pre ∧ D.S.pre ≤ D.S.lin ∧
    D.S.lin ≤ D2.feeConstant * D.W.γ * (D.W.M.rank + (r:ℝ)/d) ∧
    small * D.W.γ * ((r - D.W.M.rank : ℕ):ℝ) ≤ E.S.ad := by
  obtain ⟨⟨_,h1,_⟩,⟨_,h2⟩,h3⟩ := instance_bounds D
  have ht := coordinate_floor E.W he
  rw [hs] at ht
  have hu : D.W.psi ≤ D.W.M.rank + (r:ℝ)/d :=
    (OneBlock.psi D.W.M D.W.stage).le.trans (code_geometry hd hD).2.2
  refine ⟨h1,h3,h2.trans (mul_le_mul_of_nonneg_left hu
    (mul_nonneg large_pos.le D.W.γpos.le)),?_⟩
  rw [hc.2.2.2.1]
  exact (mul_le_mul_of_nonneg_left ht (mul_nonneg small_pos.le E.W.γpos.le)).trans
    (instance_bounds E).1.1

end
end PaperMath.Design
