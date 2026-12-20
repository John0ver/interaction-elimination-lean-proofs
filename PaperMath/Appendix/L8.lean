module

public import PaperMath.Common.GraphMatched

/-! Theorem L.8. Protocol-wise lower and upper estimates with universal constants. The witness is a fixed legal linear label and a graph test selected solely by the received value. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees JIsolation
variable {g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

def targetScale (W : Workflow (Fin r) (Fin n) 1) :=
  W.γ * (scale r + acquisition r W.L)

structure GraphLesson (W : Workflow (Fin r) (Fin n) 1) (g : ℕ) where
  base : Boundary W.M g
  draw : Draw W.M (extra r (radius r W.δ))
  sketch : Sketch base draw
  accurate : Accurate sketch.H W.p W.δ
  act : Policy sketch.H W.p g W.δ

def GraphLesson.profile (A : GraphLesson W g) : Profile (Fin r) :=
  fun x _ => A.act.fee W.w W.γ x

theorem GraphLesson.encoding (A : GraphLesson W g) :
    LinearIndependent (ZMod 2) A.sketch.H.row ∧ rowSpace A.sketch.H ≤ rowSpace W.M ∧
    ∃ C : Mat A.sketch.bits n, ∀ x, C.mulVec (W.M.mulVec x) = A.sketch.H.mulVec x := by
  obtain ⟨C,hC⟩ := A.sketch.factor
  exact ⟨A.sketch.independent,A.sketch.legal,C,fun x => by rw [hC,Matrix.mulVec_mulVec]⟩

theorem lower_L46 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (f : Profile (Fin r)) (b : Bool) (Z : W.Presentation f b) :
    targetScale W / 23360 ≤ worst f := by
  have hl : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have hs := mul_le_mul_of_nonneg_left (h.scales hl).1 W.γpos.le
  unfold targetScale
  linarith only [hs,appendix_L7 h he hp Z]

theorem upper_L46 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    ∃ A : GraphLesson W g, A.act.Reliable ∧ A.act.Capped ∧
      (A.sketch.H.rank:ℝ) ≤ 8 * (mass W.M + acquisition r W.L) ∧
      worst A.profile ≤ 2^50 * targetScale W := by
  obtain ⟨_,P,_⟩ := boundary_basis h.2.1.1.1 h.2.1.2.2.2.2
  obtain ⟨R,S,_,_,_,_,hs,hb,_,ha,_⟩ := appendix_L5 h W.noise W.δpos he P
  obtain ⟨E,hr,hc,hf⟩ := appendix_L6 h.large h.gpos S.full hs W.noise ha W.δpos he W.wpos.le W.γ
  let A : GraphLesson W g := ⟨P,R,S,ha,E⟩
  have hl : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have h1 := h.rank_price P hb
  refine ⟨A,hr,hc,h1,(worst_le _).mpr ?_⟩
  intro x _
  apply (hf x).trans
  apply (h.graph_price hl W.wpos W.γpos hp.2 h1).trans
  unfold targetScale
  linarith only [mul_le_mul_of_nonneg_left (h.scales hl).2 W.γpos.le]

theorem appendix_L8 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched) :
    (∀ f b, W.Presentation f b → targetScale W/23360 ≤ worst f) ∧
    ∃ A : GraphLesson W g, A.act.Reliable ∧ A.act.Capped ∧
      LinearIndependent (ZMod 2) A.sketch.H.row ∧ rowSpace A.sketch.H ≤ rowSpace W.M ∧
      (∃ C : Mat A.sketch.bits n, ∀ x, C.mulVec (W.M.mulVec x) = A.sketch.H.mulVec x) ∧
      (A.sketch.H.rank:ℝ) ≤ 8 * (mass W.M + acquisition r W.L) ∧
      worst A.profile ≤ 2^50 * targetScale W := by
  obtain ⟨A,hr,hc,hb,hf⟩ := upper_L46 h he hp
  exact ⟨lower_L46 h he hp,A,hr,hc,A.encoding.1,A.encoding.2.1,A.encoding.2.2,hb,hf⟩

theorem cost_L46 (h : HighGirth W.M g) (he : W.δ ≤ 1/8) (hp : W.Matched)
    (S : Classes (Fin r))
    (ho : ∀ f ∈ S.ongoing, Nonempty (W.Presentation f false))
    (hu : ∀ A : GraphLesson W g, A.act.Reliable → A.act.Capped → A.profile ∈ S.linear) :
    targetScale W/23360 ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ 2^50 * targetScale W := by
  obtain ⟨A,hr,hc,_,hf⟩ := upper_L46 h he hp
  exact infimum_bounds S (fun f hF => lower_L46 h he hp f false (ho f hF).some)
    (hu A hr hc) hf

end
end PaperMath.Graph
