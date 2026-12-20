module

public import PaperMath.Common.BCHMinimum
public import PaperMath.Common.PlanReliability

/-! I.4–I.6. A single block with the actual kernel minimum, for every
admissible noise vector and matched price satisfying the stated regime.
The direct upper bound does not invoke the interactive converse. -/
@[expose] public section
namespace PaperMath.BCH.Code
noncomputable section
open Masked LinearStageExecution FixedLesson Fees
open scoped Classical
variable {r d : ℕ} {δ w γ : ℝ} {C : Code r}

abbrev single (C : Code r) := records C.H (0 : Mask 1 r (Fin C.h))

theorem appendix_I6 (hd : C.Minimum d) (hr : 16 ≤ r)
    (hreg : D2.Regime C.single stage δ) :
    Real.log ((r:ℝ)+1) ≤ Real.log (1/δ) ∧
    (r:ℝ) * Real.log ((r:ℝ)+1) / Real.log (1/δ) ≤ 16 * geometricF (rowSpace C.H) ∧
    16 * geometricF (rowSpace C.H) ≤ 16 * geometricG (rowSpace C.H) ∧
    16 * geometricG (rowSpace C.H) ≤ 16 * ((C.h:ℝ) + (r:ℝ)/d) := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hp,hg,_⟩ := C.single_geometry hr1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr1
  have hf : 0 < geometricF (rowSpace C.H) := lt_of_lt_of_le (by positivity) hp
  have hc : geometricG (rowSpace C.H) ≤ (C.h:ℝ) + (r:ℝ)/d := by
    apply (geometricG_le (le_refl (rowSpace C.H))).trans
    unfold linearObjective
    rw [C.dim]
    exact add_le_add le_rfl hd.mass_bound
  rcases hreg with ⟨hk,_⟩ | he
  · have hh := hk 0
    rw [width] at hh
    omega
  obtain ⟨hmax,_⟩ := he
  rw [card,one_mul,uniform_P,single,phi_eq _ _ C.independent,Nat.cast_one,
    one_mul,one_mul,max_le_iff] at hmax
  have hpos : 0 < Real.log (1/δ) :=
    (Real.log_pos (lt_add_of_pos_left _ hr0)).trans_le hmax.1
  refine ⟨hmax.1,?_,mul_le_mul_of_nonneg_left hg (by norm_num),
    mul_le_mul_of_nonneg_left hc (by norm_num)⟩
  rw [div_le_iff₀ hpos,mul_comm (16 * geometricF _)]
  exact (div_le_iff₀ (by positivity)).mp hmax.2

def directFee (C : Code r) (d : ℕ) (δ w γ : ℝ) : ℝ :=
  γ * C.h + w * ((2^34:ℝ) * (Real.log (1/δ) * ((r:ℝ)/d) +
    (r:ℝ) * Real.log ((r:ℝ)+1) + Real.log (1/δ)/(r:ℝ)^2))

theorem fee_estimate (hd : C.Minimum d) (hr : 16 ≤ r)
    (hw : 0 ≤ w) (hg : 0 ≤ γ) (hp : w * Real.log (1/δ) ≤ 2*γ)
    (hreg : D2.Regime C.single stage δ) :
    C.directFee d δ w γ ≤ constant * γ * residualScale r := by
  obtain ⟨hl,h1,h2,h3⟩ := appendix_I6 hd hr hreg
  have hr1 : 1 ≤ r := by omega
  have hs : 1 ≤ residualScale r :=
    (Real.one_le_sqrt.mpr (show (1:ℝ) ≤ r by exact_mod_cast hr1)).trans (sqrt_le_scale hr1)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr1
  have h0 : 0 < Real.log (1/δ) :=
    (Real.log_pos (lt_add_of_pos_left _ hr0)).trans_le hl
  apply absorb hr1 hw hg hp hs (Nat.cast_nonneg C.h) (by positivity) (hd.cost hr1)
  have h := ((div_le_iff₀ h0).mp (h1.trans (h2.trans h3)))
  linarith only [h,mul_le_mul_of_nonneg_right (hd.cost hr1) h0.le]

theorem direct_charge (hd : C.Minimum d) (hr : 16 ≤ r) (hw : 0 ≤ w)
    (hreg : D2.Regime C.single stage δ)
    (P : Plan C.single stage δ (spaces C.H 1)) (x : Pos 1 r → ZMod 2) :
    P.meanFee w γ x ≤ C.directFee d δ w γ := by
  have h0 : 0 ≤ Real.log (1/δ) :=
    (Real.log_nonneg (by simp : (1:ℝ) ≤ (r:ℝ)+1)).trans (appendix_I6 hd hr hreg).1
  have h := P.appendix_F29 (by rw [card,one_mul]; omega) hw γ x
  rw [uniform_size C.H C.independent,Fintype.card_fin,one_mul,uniform_mass,
    uniform_P,card,one_mul,Nat.cast_one,one_mul,one_mul] at h
  apply h.trans
  unfold directFee
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd.mass_bound h0) le_rfl)
      le_rfl) (by norm_num)) hw)

theorem appendix_I5 (hd : C.Minimum d) (hr : 16 ≤ r) (hδ : 0 < δ)
    (p : Pos 1 r → ℝ) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (hw : 0 ≤ w) (hg : 0 ≤ γ) (hprice : w * Real.log (1/δ) ≤ 2*γ)
    (hreg : D2.Regime C.single stage δ) :
    C.directFee d δ w γ ≤ constant * γ * residualScale r ∧
    ∃ P : Plan C.single stage δ (spaces C.H 1),
      P.lesson = rawLesson C.H 0 C.independent ∧ P.Capped ∧
      P.lesson.matrix.rank = C.h ∧
      P.Reliable ∧
      ∀ x, P.meanFee w γ x ≤ C.directFee d δ w γ := by
  obtain ⟨P,hl,hc⟩ := rawPlan C.H (0 : Mask 1 r (Fin C.h)) C.independent
    (by omega) le_rfl (by simpa using hr) p hp hδ
    (by simpa only [one_mul] using (appendix_I6 hd hr hreg).1)
  refine ⟨fee_estimate hd hr hw hg hprice hreg,P,hl,hc,?_,P.reliable le_rfl,
    direct_charge hd hr hw hreg P⟩
  rw [P.lesson.matrix_rank]
  simp [spaces,current_dim C.H C.independent]

end
end PaperMath.BCH.Code
