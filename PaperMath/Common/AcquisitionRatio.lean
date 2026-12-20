module

public import PaperMath.Common.AcquisitionAverage
public import PaperMath.Common.BCHSeparation
public import PaperMath.Common.CubicScale
public import PaperMath.Common.OneBlock

/-! The arbitrary- and matched-price conclusions of H.1, including
the precise comparison against the full-knowledge geometric term. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open Filter Topology
variable {R : ℕ} {γ w L δ K : ℝ}

def F (R : ℕ) := geometricF (⊤ : Submodule (ZMod 2) (Fin R → ZMod 2))

theorem geometry (hR : 1 ≤ R) :
    1 ≤ F R ∧ Real.sqrt R / 4 ≤ F R ∧ F R ≤ 4 * residualScale R := by
  have ht : 1 ≤ Fintype.card (Fin R) := by simpa using hR
  exact ⟨one_le_geometricF _ ht,by simpa [F] using sqrt_quarter_le_geometricF ⊤ ht,
    (geometricF_le_geometricG _).trans (Cubic.check_bound R)⟩

theorem log_eight (hd : 0 < δ) (he : δ ≤ 1/8) : 2 ≤ Real.log (1/δ) := by
  have ht := Real.log_le_log (show (0:ℝ)<2^3 by norm_num)
    (show (2:ℝ)^3 ≤ 1/δ from (le_div_iff₀ hd).mpr (by linarith))
  rw [Real.log_pow] at ht
  push_cast at ht
  linarith [two_thirds_lt_log_two]

theorem min_price (hg : 0 < γ) (hL : 2 ≤ L) (hp : γ/2 ≤ w * L) :
    γ / (2*L) ≤ min γ w := by
  rw [le_min_iff,div_le_iff₀ (by linarith : 0 < 2*L),div_le_iff₀ (by linarith : 0 < 2*L)]
  exact ⟨by nlinarith,by linarith⟩

theorem ratio (hR : 1 ≤ R) (hg : 0 < γ) (hL : 0 < L) (hk : γ * R / (8*L) ≤ K) :
    BCH.separation R / (32 * L) ≤ K / (γ * F R) := by
  have hf := zero_lt_one.trans_le (geometry hR).1
  have hs : 0 ≤ BCH.separation R := Real.sqrt_nonneg _
  rw [le_div_iff₀ (mul_pos hg hf)]
  apply le_trans _ hk
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (geometry hR).2.2 hs
  have he := BCH.separation_product hR
  have hb : BCH.separation R * F R ≤ 4 * R := by linarith only [ht,he]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_pos hg hL).le]

theorem unbounded (L g b : ℕ → ℝ) (hL : ∀ᶠ R in atTop, 0 < L R)
    (hg : ∀ᶠ R in atTop, 0 < g R)
    (hk : ∀ᶠ R in atTop, g R * R / (8 * L R) ≤ b R)
    (ht : Tendsto (fun R => L R / BCH.separation R) atTop (𝓝 0)) :
    Tendsto (fun R => b R / (g R * F R)) atTop atTop := by
  have hp : Tendsto (fun R => 32 * (L R / BCH.separation R)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul 32,?_⟩
    filter_upwards [hL,BCH.separation_grows.eventually (eventually_gt_atTop 0)] with R hl hs
    change 0 < 32 * (L R / BCH.separation R)
    positivity
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.comp hp)
  filter_upwards [hL,hg,hk,eventually_ge_atTop 1] with R hl hg hk hr
  simpa only [Function.comp_apply,← mul_div_assoc,inv_div] using ratio hr hg hl hk

end
end PaperMath.Acquisition

namespace PaperMath.Fees.Workflow
noncomputable section
open Acquisition
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {b : Bool}

theorem Presentation.acquisition (Z : W.Presentation f b) (he : W.δ ≤ 1/8) :
    (Fintype.card ι:ℝ)/4 ≤ Z.C.meanCount ∧
    (Fintype.card ι:ℝ)/4 * min W.γ W.w ≤ worst f :=
  Z.C.appendix_H1 W.large W.wpos W.γpos Z.budget he Z.reliable

theorem Presentation.matched_acquisition (Z : W.Presentation f b)
    (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L) :
    W.γ * Fintype.card ι / (8*W.L) ≤ worst f := by
  have hl : 2 ≤ W.L := log_eight W.δpos he
  have hl' : 0 < W.L := by linarith
  apply le_trans _ (Z.acquisition he).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (min_price W.γpos hl hp)
    (show 0 ≤ (Fintype.card ι:ℝ)/4 by positivity))
  exact le_of_eq (by field_simp; ring)

theorem acquisition_infimum (W : Workflow ι ρ m) (he : W.δ ≤ 1/8) (hp : W.γ/2 ≤ W.w * W.L)
    (S : Classes ι) (hs : W.Presented S) (hne : S.ongoing.Nonempty) :
    W.γ * Fintype.card ι / (8*W.L) ≤ S.ad := by
  apply Fees.lower hne
  intro f hf
  obtain ⟨Z⟩ := hs.ongoing f hf
  exact Z.matched_acquisition he hp

end
end PaperMath.Fees.Workflow
