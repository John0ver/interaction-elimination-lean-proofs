module

public import PaperMath.Common.RelationalGap
public import PaperMath.Common.ComponentExample

/-! Proposition N.3, final PDF physical pages 98–99. All bounds apply
regardless of the order of the forest edges and of the past masks.
Balanced parts are needed only to specify the family, not in the estimates. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open Fees BCH Masked Filter Topology
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (T : Forest r (count r))
  (P : Mask m r (Fin (r-count r))) (B : Setup m r γ)

theorem direct (f : Profile (Pos m r)) (b : Bool) (X : (B.job T.Q P).Presentation f b) :
    small * γ * (B.job T.Q P).phi ≤ worst f ∧
    small / 4 * γ * ((m:ℝ)*Real.sqrt r) ≤ worst f := by
  have hl : small * γ * (B.job T.Q P).phi ≤ worst f :=
    X.lower (B.matched_job _ _).1 (Or.inr (T.regime P B))
  have h := mul_le_mul_of_nonneg_left (B.lower_phi T.Q P) (mul_nonneg small_pos.le B.positive.le)
  exact ⟨hl,by linarith only [hl,h]⟩

theorem infima (A : Classes (Pos m r))
    (cov : ∀ f ∈ A.ongoing, Nonempty ((B.job T.Q P).Presentation f false))
    (D : (B.job T.Q P).Initial) (hm : initialProfile D ∈ A.initial) :
    let W := B.job T.Q P
    small * γ * W.phi ≤ A.ad ∧ A.ad ≤ A.pre ∧ A.pre ≤ D2.feeConstant * γ * W.phi ∧
      small / 4 * γ * ((m:ℝ)*Real.sqrt r) ≤ A.ad := by
  have hn : A.initial.Nonempty := ⟨_,hm⟩
  have ht := hn.mono A.initial_ongoing
  have h f hf := direct T P B f false (cov f hf).some
  have hl f hf := (h f hf).1
  exact ⟨Fees.lower ht hl,inclusion hl hn A.initial_ongoing,
    (upper (fun f hf => hl f (A.initial_ongoing hf)) hm).trans
      ((worst_le _).mpr fun x _ => D.expected_fee x),
    Fees.lower ht (fun f hf => (h f hf).2)⟩

theorem appendix_N3 :
    let W := B.job T.Q P
    W.Matched ∧ W.Regime ∧
    W.M.rank = m*(r-count r) ∧ W.residual = (m:ℝ)*count r ∧
    W.phi = (m:ℝ)*geometricF (rowSpace T.Q) ∧
    (m:ℝ) * Real.sqrt r / 4 ≤ W.phi ∧
    W.phi ≤ (m:ℝ)*((count r:ℝ) + 3 * residualScale r) ∧
    (∀ j i x, ∃ y, W.M.mulVec y = W.M.mulVec x ∧
      (∀ t : Pos m r, t.1 < j → y t = x t) ∧ y (j,i) ≠ x (j,i)) ∧
    (∀ f b, W.Presentation f b → small * γ * W.phi ≤ worst f ∧
      small / 4 * γ * ((m:ℝ)*Real.sqrt r) ≤ worst f) ∧
    (∃ D : W.Initial, worst (initialProfile D) ≤ D2.feeConstant * γ * W.phi) ∧
    W.w * W.L / (2 * Real.log 7) * W.residual =
      Real.log 2 / (2 * Real.log 7) * γ * ((m:ℝ)*count r) ∧
    W.residual / W.phi ≤ 8 / fourth r ∧
    small / 8 * fourth r * (W.w * W.L / (2 * Real.log 7) * W.residual) ≤
      small * γ * W.phi := by
  have hp := B.matched_job T.Q P
  have hr : (B.job T.Q P).Regime := Or.inr (T.regime P B)
  obtain ⟨_,ha,_,hb,hc,hd,he⟩ := T.appendix_N13 P B.pos
  obtain ⟨D,_,hD,_⟩ := (B.job T.Q P).witnesses hp hr
  exact ⟨hp,hr,ha,hb,hc,hd,he,T.unknown P,direct T P B,⟨D,(worst_le _).mpr hD⟩,
    T.residual_term P B,(T.ratio P B).1,T.gap P B⟩

theorem limits (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) :
    Tendsto count atTop atTop ∧ Tendsto (fun n => (count n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n => L (k n) n / ((k n * n:ℕ):ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => 8 / fourth n) atTop (𝓝 0) ∧
    Tendsto (fun n => small / 8 * fourth n) atTop atTop :=
  ⟨count_large,count_fraction,sublinear_confidence k hk,ratio_tends_zero,gap_grows⟩

end
end PaperMath.Relational
