module

public import PaperMath.Appendix.H1
public import PaperMath.Appendix.H3

/-! Corollary H.4. Sufficient and necessary confidence scales and
the corresponding divergence for arbitrary families with growing width. -/
@[expose] public section
namespace PaperMath.Acquisition
noncomputable section
open Fees Filter Topology
open scoped Classical
variable {R : ℕ} {ρ : Type*} (W : Workflow (Fin R) ρ 1)

theorem sufficient_regime (hm : rowSpace W.M = ⊤) (hl : 32*T R ≤ W.L) :
    W.Regime := by
  have hr : 16 ≤ R := by simpa using W.large
  have hf := F_pos (show 1 ≤ R by omega)
  have ht := T_pos hr
  have hk := workflowTker_nonneg W.M W.stage
  obtain ⟨h1,_,h2⟩ := scale hr
  right
  have he : workflowPhi W.M W.stage = F R := full_geometry W hm
  rw [he,OneBlock.acq,Fintype.card_fin]
  refine ⟨max_le (by change _ ≤ W.L; linarith) ?_,?_⟩
  · have h : R * Real.log ((R:ℝ)+1) = T R * F R := (div_mul_cancel₀ _ hf.ne').symm
    rw [h,div_le_iff₀ (by positivity)]
    change _ ≤ W.L * _
    have he' : T R ≤ 16 * W.L := by linarith
    linarith only [mul_le_mul_of_nonneg_right he' hf.le]
  · change _ ≤ W.L + _
    linarith

theorem sufficient_protocols (hm : rowSpace W.M = ⊤) (hp : W.Matched) (hl : 32*T R ≤ W.L) :
    (∀ f b, W.Presentation f b → small * W.γ * F R ≤ worst f) ∧
    ∃ P : W.Initial, worst (initialProfile P) ≤ D2.feeConstant * W.γ * F R := by
  have hr := sufficient_regime W hm hl
  obtain ⟨P,_,hP,_⟩ := W.witnesses hp hr
  rw [← full_geometry W hm]
  exact ⟨fun _ _ Z => Z.lower hp.1 hr,P,(worst_le _).mpr hP⟩

theorem appendix_H4 (hm : rowSpace W.M = ⊤) (hp : W.Matched) (hl : 32*T R ≤ W.L)
    (S : Classes (Fin R)) (hs : W.Presented S) (P : W.Initial)
    (hi : initialProfile P ∈ S.initial) :
    small * W.γ * F R ≤ S.ad ∧ S.ad ≤ S.pre ∧
    S.pre ≤ D2.feeConstant * W.γ * F R := by
  have hw (f) (hf : f ∈ S.ongoing) : small * W.γ * F R ≤ worst f := by
    obtain ⟨Z⟩ := hs.ongoing f hf
    rw [← full_geometry W hm]
    exact Z.lower hp.1 (sufficient_regime W hm hl)
  refine ⟨Fees.lower ⟨_,S.initial_ongoing hi⟩ hw,Fees.inclusion hw ⟨_,hi⟩ S.initial_ongoing,?_⟩
  apply le_trans (Fees.upper (fun f hf => hw f (S.initial_ongoing hf)) hi)
  rw [← full_geometry W hm]
  exact initial_worst P

section Family
variable {I : Type*} {l : Filter I} {r : I → ℕ} {σ : I → Type*}
    (U : ∀ i, Workflow (Fin (r i)) (σ i) 1)
    (S : ∀ i, Classes (Fin (r i)))
    (hr : Tendsto r l atTop)
    (he : ∀ i, (U i).δ ≤ 1/8) (hp : ∀ i, (U i).γ/2 ≤ (U i).w * (U i).L)
    (hs : ∀ i, (U i).Presented (S i)) (hn : ∀ i, (S i).ongoing.Nonempty)

include hr he hp hs hn in
theorem necessary {D : ℝ}
    (hk : ∀ᶠ i in l, (S i).ad ≤ D * (U i).γ * F (r i)) :
    ∀ᶠ i in l, r i * Real.log (r i) ≤ 256 * Real.log 7 * (D+1) * ((U i).L * F (r i)) ∧
      T (r i) ≤ 512 * Real.log 7 * (D+1) * (U i).L := by
  filter_upwards [hr.eventually (thin_eventually (D+1)),hk] with i h1 h2
  exact product_of_infimum (U i) (he i) (hp i) h1 (hs i) (hn i) h2

include hr he hp hs hn in
theorem divergence
    (hl : Tendsto (fun i => (U i).L / T (r i)) l (𝓝 0)) :
    Tendsto (fun i => (S i).ad / ((U i).γ * F (r i))) l atTop := by
  refine tendsto_atTop.2 fun D => ?_
  have h := hl.const_mul (512 * Real.log 7 * (D+1))
  rw [mul_zero] at h
  filter_upwards [hr.eventually (thin_eventually (D+1)),h.eventually (gt_mem_nhds zero_lt_one)]
    with i h1 h2
  have hR : 16 ≤ r i := by simpa using (U i).large
  rw [← mul_div_assoc,div_lt_iff₀ (T_pos hR),one_mul] at h2
  apply le_of_not_gt
  intro hc
  have hb := (div_lt_iff₀ (mul_pos (U i).γpos (F_pos (by omega)))).mp hc
  rw [← mul_assoc] at hb
  exact h2.not_ge (product_of_infimum (U i) (he i) (hp i) h1 (hs i) (hn i) hb.le).2

include hr he hp hs hn in
theorem sqrt_divergence
    (hl : Tendsto (fun i => (U i).L / Real.sqrt (r i * Real.log (r i))) l (𝓝 0)) :
    Tendsto (fun i => (S i).ad / ((U i).γ * F (r i))) l atTop := by
  apply divergence U S hr he hp hs hn
  have h := hl.const_mul 5
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · apply Eventually.of_forall
    intro i
    have hR : 16 ≤ r i := by simpa using (U i).large
    exact div_nonneg (le_trans (by norm_num) (log_eight (U i).δpos (he i))) (T_pos hR).le
  · apply Eventually.of_forall
    intro i
    have hR : 16 ≤ r i := by simpa using (U i).large
    have hl' : 0 ≤ (U i).L := le_trans (by norm_num) (log_eight (U i).δpos (he i))
    have hrr : (0:ℝ) < r i := Nat.cast_pos.mpr (by omega)
    have hll : 0 < Real.log (r i) := lt_of_lt_of_le (by norm_num) (logs hR).1
    rw [← mul_div_assoc,div_le_div_iff₀ (T_pos hR) (Real.sqrt_pos.mpr (mul_pos hrr hll))]
    linarith only [mul_le_mul_of_nonneg_left (sqrt_scale hR) hl']

end Family
end
end PaperMath.Acquisition
