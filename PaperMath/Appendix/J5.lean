module

public import PaperMath.Appendix.J4
public import PaperMath.Common.SublinearRank

/-! Corollary J.5. The threshold is independent of all label,
policy, and observation parameters except epsilon. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open Filter RankLesson Observation
open scoped Classical
variable {R : ℕ} {ρ : Type*} {W : Workflow (Fin R) ρ 1} {ε : ℝ}
  {f : Profile (Fin R)} {b : Bool}

theorem Presentation.sublinear_lower [Finite ρ]
    (Z : W.Presentation f b) (he' : ε < 1) (hr : Large ε R)
    (hh : (W.M.rank:ℝ) ≤ (R:ℝ)^(1-ε)) (hd : W.δ = 1/8) (hp : W.Matched) :
    ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ worst f := by
  have h := Z.C.appendix_J44 W.large hd.le Z.reliable
    (Z.C.queries_integrable W.wpos W.γpos.le Z.budget)
  rw [Fintype.card_fin,Z.matrix_eq] at h
  have hn := reads_lower he' hr hh h
  have hw := (fixed_prices W.wpos (by rw [L,hd]) hp).1
  have hf := ((le_div_iff₀ W.wpos).mp (Z.C.uniform_budget W.wpos W.γpos Z.budget).2)
  apply le_trans _ hf
  convert mul_le_mul hn hw (div_nonneg W.γpos.le (by norm_num)) Z.C.uniformReads_nonneg using 1
  ring

theorem sublinear_upper (W : Workflow (Fin R) ρ 1) (hd : W.δ = 1/8) (hp : W.Matched) :
    worst (majorityProfile W.stage W.p W.δ W.w) ≤ 128 * W.γ * R * Real.log R := by
  have hr : 16 ≤ R := by simpa using W.large
  have hr' : (16:ℝ) ≤ R := by exact_mod_cast hr
  have ht : 0 < (R:ℝ) := by linarith
  have hw := (fixed_prices W.wpos (by rw [L,hd]) hp).2
  have hv := (W.singleton_upper hd.le).2.2.2
  rw [Fintype.card_fin,hd] at hv
  have hl := Real.log_le_log (by positivity : (0:ℝ)<R/(1/8:ℝ))
    (by nlinarith : (R:ℝ)/(1/8:ℝ) ≤ (R:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hnl : 0 ≤ Real.log R := by linarith [(Acquisition.logs hr).1]
  have h1 := mul_le_mul_of_nonneg_left hl (mul_pos W.wpos ht).le
  have h2 := mul_le_mul_of_nonneg_right hw (mul_nonneg ht.le hnl)
  rw [hd]
  apply hv.trans
  linarith only [h1,h2]

theorem appendix_J45 [Finite ρ] (he' : ε < 1) (hr : Large ε R)
    (hh : (W.M.rank:ℝ) ≤ (R:ℝ)^(1-ε)) (hd : W.δ = 1/8) (hp : W.Matched)
    (S : Classes (Fin R)) (hs : W.Presented S)
    (hm : majorityProfile W.stage W.p W.δ W.w ∈ S.linear) :
    ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ S.ad ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ 128 * W.γ * R * Real.log R := by
  have h (f) (hf : f ∈ S.ongoing) :
      ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ worst f := by
    obtain ⟨Z⟩ := hs.ongoing f hf
    exact Z.sublinear_lower he' hr hh hd hp
  obtain ⟨ha,hb⟩ := S.equation_22 h ⟨_,hm⟩
  exact ⟨Fees.lower ⟨_,S.initial_ongoing (S.linear_initial hm)⟩ h,ha,hb,
    (Fees.upper (fun f hf => h f (S.initial_ongoing (S.linear_initial hf))) hm).trans
      (W.sublinear_upper hd hp)⟩

theorem appendix_J5 [Finite ρ] (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ R : ℕ in atTop, ∀ W : Workflow (Fin R) ρ 1,
      (W.M.rank:ℝ) ≤ (R:ℝ)^(1-ε) → W.δ = 1/8 → W.Matched →
      ∀ S : Classes (Fin R), W.Presented S →
      majorityProfile W.stage W.p W.δ W.w ∈ S.linear →
      ε / (384 * Real.log 7) * W.γ * R * Real.log R ≤ S.ad ∧
      S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ 128 * W.γ * R * Real.log R := by
  filter_upwards [eventually_large he] with R hr
  intro W hh hd hp S hs hm
  exact appendix_J45 he' hr hh hd hp S hs hm

end
end PaperMath.Fees.Workflow
