module

public import PaperMath.Common.AcquisitionFamily
public import PaperMath.Common.AcquisitionInformation

/-! Proposition H.1. The actual ledger lower bound does not assume the
confidence regime of Theorem 3.1. The same is true of the full-knowledge
obstruction and its rational specialization. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open Acquisition
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E m} (C : X.Ledger) {w γ δ K : ℝ}

theorem appendix_H8 (hm : 1 ≤ m) (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    ((1-δ)*Fintype.card ι - 2*Acquisition.entropy δ - δ*Real.logb 2 m - 1)/2 ≤
      C.meanCount := by
  apply le_trans _ (C.acquisition_bound hw hg hK hrisk)
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    (show (1:ℝ) ≤ m by exact_mod_cast hm)
  linarith only [hd,(entropy_bounds hd he).1,mul_nonneg hd.le hl]

end
end PaperMath.Observation.Experiment.Ledger

namespace PaperMath.Acquisition
noncomputable section
open Fees Filter Topology
open scoped Classical
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)

theorem full_geometry (h : rowSpace W.M = ⊤) : W.phi = F R := by
  rw [Workflow.phi,OneBlock.phi,h]
  rfl

theorem appendix_H2 (h : rowSpace W.M = ⊤) (he : W.δ ≤ 1/8) (hp : W.γ / 2 ≤ W.w * W.L)
    (S : Classes (Fin R)) (hs : W.Presented S) (hne : S.ongoing.Nonempty) :
    W.γ * R / (8 * W.L) ≤ S.ad ∧
    BCH.separation R / (32 * W.L) ≤ S.ad / (W.γ * W.phi) := by
  have hk := W.acquisition_infimum he hp S hs hne
  rw [Fintype.card_fin] at hk
  have hr : 16 ≤ R := by simpa using W.large
  rw [full_geometry W h]
  exact ⟨hk,ratio (by omega) W.γpos
    ((by norm_num : (0:ℝ)<2).trans_le (log_eight W.δpos he)) hk⟩

namespace Dyadic

def job (hr : 16 ≤ R) : Workflow (Fin R) (Fin R) 1 where
  M := 1
  stage _ := 0
  nonempty j := by rw [OneBlock.width,Fintype.card_fin]; omega
  large := by simpa using hr
  p _ := 1/4
  noise _ := by norm_num
  δ := δ R
  δpos := (prices hr).1
  w := w R
  wpos := (prices hr).2.2.1
  γ := 1
  γpos := zero_lt_one

theorem full (hr : 16 ≤ R) : rowSpace (job hr).M = ⊤ := by
  change rowSpace (1 : Matrix (Fin R) (Fin R) (ZMod 2)) = ⊤
  apply Submodule.eq_top_of_finrank_eq
  rw [rowSpace,← Matrix.rank_eq_finrank_span_row,Matrix.rank_one,Module.finrank_pi]

theorem matched (hr : 16 ≤ R) : (job hr).Matched := by
  change 1/2 ≤ w R * L R ∧ w R * L R ≤ 2 * 1
  rw [(prices hr).2.2.2.1]
  constructor <;> linarith [two_thirds_lt_log_two,Real.log_two_lt_d9]

theorem divergence (b : ℕ → ℝ)
    (hb : ∀ R, ∀ hr : 16 ≤ R, ∃ f u, Nonempty ((job hr).Presentation f u) ∧ worst f ≤ b R) :
    Tendsto (fun R => b R / F R) atTop atTop := by
  have hl : ∀ᶠ R in atTop, 0 < L R := by
    filter_upwards [eventually_ge_atTop 16] with R hr
    obtain ⟨_,_,_,_,h1,h2,_⟩ := prices hr
    linarith
  suffices ∀ᶠ R : ℕ in atTop, 1 * (R:ℝ) / (8 * L R) ≤ b R by
    simpa using unbounded L (fun _ => 1) b hl (Eventually.of_forall fun _ => zero_lt_one)
      this little
  filter_upwards [eventually_ge_atTop 16] with R hr
  obtain ⟨f,u,⟨Z⟩,hz⟩ := hb R hr
  have h := Z.matched_acquisition (prices hr).2.1 (matched hr).1
  rw [Fintype.card_fin] at h
  exact h.trans hz

theorem outside : ∀ᶠ R in atTop, ∀ hr : 16 ≤ R, ¬ (job hr).Regime := by
  filter_upwards [little.eventually (gt_mem_nhds (show (0:ℝ)<1/64 by norm_num))]
    with R ht hr
  let W := job hr
  have hr' : 1 ≤ R := by omega
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr'
  have hb : 0 < Real.logb 2 ((R:ℝ)+1) := zero_lt_one.trans_le (one_le_logb_two_succ hr')
  have hs : 0 < BCH.separation R := by unfold BCH.separation; positivity
  have hu := (div_lt_iff₀ hs).mp ht
  have hd := (prices hr).2.2.2.2
  have hm : 1 ≤ Real.log ((R:ℝ)+1) :=
    (le_trans (by norm_num : (1:ℝ) ≤ 2) hd.1).trans
      (Real.log_le_log hp (le_add_of_nonneg_right zero_le_one))
  rintro (⟨h,_⟩|h)
  · have h0 := h 0
    rw [OneBlock.width,Fintype.card_fin] at h0
    omega
  · have he : W.proposal / (16 * W.phi) ≤ L R := (le_max_right _ _).trans h.1
    have hf : W.phi ≤ 4 * residualScale R :=
      (full_geometry W (full hr)).le.trans (geometry hr').2.2
    have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<16) W.phi_pos)).mp he
    rw [Workflow.proposal,OneBlock.acq,Fintype.card_fin] at h1
    have hu' : 0 < residualScale R := by unfold residualScale; positivity
    linarith only [h1,mul_le_mul_of_nonneg_left hm hp.le,
      mul_le_mul_of_nonneg_left hf (show 0 ≤ L R by linarith [hd.1,hd.2.1]),
      mul_lt_mul_of_pos_right hu hu',BCH.separation_product hr']

end Dyadic
end
end PaperMath.Acquisition
