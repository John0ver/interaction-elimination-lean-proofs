module

public import PaperMath.Common.ZeroGeometry
public import PaperMath.Common.PriceWindow

/-! Consequences of H.10 and H.13 for a fixed price window and for
families with sublogarithmic confidence. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open Filter Topology PriceWindow
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι}
universe a e

def counts (Z : Both.{a,e} W f) : Counts ι where
  paid x b := (Z b).C.meanPaid x
  queries x b := ∑ i, (Z b).C.meanQueries x i
  paid_nonneg x b := (Z b).C.meanPaid_nonneg x
  queries_nonneg x b := Finset.sum_nonneg fun i _ => (Z b).C.meanQueries_nonneg x i

theorem prices_exact (Z : Both.{a,e} W f) : bill W.γ W.w (counts Z) = f := by
  funext x b
  exact ((Z b).fee_eq x).symm

theorem prices_compare (hl : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L)
    {l u : ℝ} (ha : 0 < l) (hb : l ≤ u)
    (hw : l ≤ W.w * W.L / W.γ ∧ W.w * W.L / W.γ ≤ u)
    {C : Set (Counts ι)} (hc : C.Nonempty) :
    let v := reference W.γ W.L
    (0 < v ∧ W.γ / 2 ≤ v * W.L ∧ v * W.L ≤ W.γ) ∧
    min 1 l * cost W.γ v C ≤ cost W.γ W.w C ∧
    cost W.γ W.w C ≤ max 1 (2*u) * cost W.γ v C := by
  have hr : (16:ℝ) ≤ Fintype.card ι := by exact_mod_cast W.large
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^3)
    (by linarith : (2:ℝ)^3 ≤ Fintype.card ι + 1)
  rw [Real.log_pow] at h
  push_cast at h
  have hl' : 2 ≤ W.L := by linarith [two_thirds_lt_log_two]
  exact ⟨balanced hl' W.γpos,PriceWindow.compare hl' W.γpos ha hb hw hc⟩

theorem singleton_divergence (L γ K : ℕ → ℝ)
    (hl : ∀ᶠ R in atTop, 0 < L R) (hg : ∀ᶠ R in atTop, 0 < γ R)
    (ht : Tendsto (fun R : ℕ => L R / Real.log R) atTop (𝓝 0))
    (hk : ∀ᶠ R in atTop, 7 / (128 * Real.log 7) * γ R * R *
      (1 + Real.log R / L R) ≤ K R) :
    Tendsto (fun R => K R / (γ R * R)) atTop atTop := by
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  have hp : Tendsto (fun R : ℕ => 128 * Real.log 7 / 7 * (L R / Real.log R))
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul (128 * Real.log 7 / 7),?_⟩
    filter_upwards [hl,eventually_gt_atTop 1] with R hR hr
    have hr' := Real.log_pos (show (1:ℝ)<R by exact_mod_cast hr)
    change 0 < 128 * Real.log 7 / 7 * (L R / Real.log R)
    positivity
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.comp hp)
  filter_upwards [hl,hg,hk,eventually_gt_atTop 1] with R hL hγ hK hr
  have hr' := Real.log_pos (show (1:ℝ)<R by exact_mod_cast hr)
  rw [Function.comp_apply,le_div_iff₀ (by positivity : (0:ℝ)<γ R * R)]
  apply le_trans _ hK
  rw [mul_inv,inv_div,inv_div]
  have hc : 0 ≤ 7 / (128 * Real.log 7) * γ R * R := by positivity
  linarith only [hc]

end
end PaperMath.Fees.Workflow
