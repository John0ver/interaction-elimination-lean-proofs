module

public import PaperMath.Common.BridgeAllMain
public import PaperMath.Common.BridgeBCH

/-! Corollary 4.4. A single sublinear-rank family, with uniform divergence of actual fee ratios over all positive block counts and common prices. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson BCH Masked CoordinateRecord Filter


open scoped Topology
namespace AllFees
variable {m r : ℕ} {γ : ℝ}

def same_rank (B : Setup m r γ) (C : Code r) (S : Finset (Fin r)) : Prop :=
  let W := B.job C.H 0
  let V := B.coordJob (revelation S)
  W.M.rank = m*C.h ∧ V.M.rank = m*C.h ∧
    V.stage = W.stage ∧ V.p = W.p ∧ V.δ = W.δ ∧ V.w = W.w ∧ V.γ = W.γ ∧
    W.Matched ∧ V.Matched ∧ W.Regime ∧ V.Regime ∧
    coordConstant * γ * ((m:ℝ)*r) ≤ (cost V .ongoing).toReal ∧
    0 < (cost W .ongoing).toReal ∧
    (cost W .ongoing).toReal ≤ (cost W .initial).toReal ∧
    (cost W .initial).toReal ≤ (cost W .linear).toReal ∧
    (cost W .linear).toReal ≤ constant * γ * ((m:ℝ)*residualScale r) ∧
    ratioConstant * separation r ≤ (cost V .ongoing).toReal / (cost W .ongoing).toReal ∧
    realizes W .linear (constant * γ * ((m:ℝ)*residualScale r))
      (Correction.hardCap (Fintype.card (Pos m r)) W.L)

theorem equation_45 (B : Setup m r γ) (C : Code r) (hr : 256 ≤ r)
    (S : Finset (Fin r)) (hs : S.card = C.h) : same_rank B C S := by
  have hh : 2*S.card ≤ r := by rw [hs]; exact (C.appendix_F32 hr).2.le
  have hrank : (records (revelation S) (0 : Mask m r S)).rank = m*C.h := by
    rw [Masked.rank _ _ (CoordinateRecord.independent S),Fintype.card_coe,hs]
  have hc := (C.high_nullity (0 : Mask m r (Fin C.h)) hr).1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Bridge.equation_45 B C hr S hs
  obtain ⟨_,_,_,_,_,P,hP,hf⟩ := coded B C 0
  have hm := B.coded_regime C 0
  have ht := hP.product (Observation.regime_log_bound hm)
  unfold same_rank
  dsimp only
  rw [(finite (B.coordJob (revelation S)) .ongoing).2,
    (finite (B.job C.H 0) .ongoing).2,(finite (B.job C.H 0) .initial).2,
    (finite (B.job C.H 0) .linear).2]
  exact ⟨hc,hrank,rfl,rfl,rfl,rfl,rfl,B.matched_job _ _,B.matched_job _ _,hm,
    Or.inr (B.coordinate_branch (row_eq S) hh),h₁,h₂,h₃,h₄,h₅,h₆,realizes_linear ht hf⟩

theorem corollary_44 :
    ∃ C : ∀ r, Code r, Tendsto (fun r => ((C r).h:ℝ)/r) atTop (𝓝 0) ∧
    ∀ M : ℝ, ∀ᶠ r in atTop, ∃ S : Finset (Fin r),
      S.card = (C r).h ∧ (C r).H.rank = (revelation S).rank ∧
      ((C r).h:ℝ) ≤ 4 * residualScale r ∧
      ∀ (m : ℕ) (γ : ℝ), 1 ≤ m → 0 < γ →
      ∃ B : Setup m r γ, same_rank B (C r) S ∧
        M ≤ (cost (B.coordJob (revelation S)) .ongoing).toReal /
          (cost (B.job (C r).H 0) .ongoing).toReal := by
  let C : ∀ r, Code r := fun r => Classical.choice (code_exists r)
  refine ⟨C,sublinear_rank C,?_⟩
  intro M
  filter_upwards [eventually_ge_atTop 256,
    separation_grows.eventually (eventually_ge_atTop (M / ratioConstant))] with r hr ht
  obtain ⟨hu,hv⟩ := (C r).appendix_F32 hr
  obtain ⟨S,hs⟩ := coordinates (by omega : (C r).h ≤ r)
  refine ⟨S,hs,(C r).rank.trans ((CoordinateRecord.rank S).trans hs).symm,hu,?_⟩
  intro m γ hm hg
  let B : Setup m r γ := ⟨hm,by omega,hg⟩
  refine ⟨B,equation_45 B (C r) hr S hs,?_⟩
  rw [(finite _ .ongoing).2,(finite _ .ongoing).2]
  have h : M ≤ ratioConstant * separation r := by
    rw [mul_comm]; exact (div_le_iff₀ ratio_pos).mp ht
  exact h.trans (Bridge.equation_45 B (C r) hr S hs).2.2.2.2.2

end AllFees

end
end PaperMath.Bridge
