module

public import PaperMath.Common.BridgeGraphMajority

/-! L.17. Actual basis and zero-record profiles at matched prices, including a two-sided zero-record comparison. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph BoundedBlock
variable {n r g : ℕ} {γ : ℝ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem equation_L17 (h : HighGirth D g) (hγ : 0 < γ) (B : RowBasis D) :
    γ * r / 8 ≤ γ * B.rows ∧ γ * B.rows = γ * D.rank ∧ γ * D.rank ≤ 2*γ*r/5 := by
  obtain ⟨hl,hu⟩ := basis_price h hγ B
  rw [B.size] at hu
  exact ⟨hl,congrArg (fun k : ℕ => γ * (k:ℝ)) B.size,hu⟩

def RowMajority {ι ρ κ : Type} [Fintype ι] [Fintype κ]
    (W : Workflow ι ρ 1) (S : Matrix κ ι (ZMod 2)) : Prop :=
    let v := (Fintype.card ι:ℝ) * samples (Fintype.card ι) W.δ
    v ≤ 56*Fintype.card ι*W.L ∧
    ∃ Q : Strategy W (κ → ZMod 2),
      (∀ x, Q.encode (W.M.mulVec x) = S.mulVec x) ∧ Q.width = Fintype.card κ ∧
      Q.Safe ∧ Q.Capped v ∧ Q.fees ∈ (Limited.family W v).linear ∧
      (∀ x b, Q.fees x b = W.γ * Fintype.card κ + W.w*v) ∧
      worst Q.fees ≤ 113*W.γ*Fintype.card ι

theorem rows_witness_L17 {ι ρ κ : Type} [Fintype ι] [Fintype κ]
    (W : Workflow ι ρ 1) (S : Matrix κ ι (ZMod 2)) (hS : rowSpace S ≤ rowSpace W.M)
    (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) (hp : W.w * W.L ≤ 2*W.γ)
    (hb : W.γ * Fintype.card κ ≤ 2 * W.γ * Fintype.card ι / 5) :
    RowMajority W S := by
  unfold RowMajority
  obtain ⟨hv,hw,Q,hq,hm,hr,hc,he,hf⟩ := majority_rows W S hS hL hp
  refine ⟨hv,Q,hq,hm,hr,hc,he,hf,(worst_le _).mpr ?_⟩
  intro x b
  apply (hf x b).le.trans
  apply (add_le_add hb hw).trans
  linarith only [mul_nonneg W.γpos.le (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

theorem basis_witness_L17 (h : HighGirth D g) (hγ : 0 < γ) (B : RowBasis D) :
    RowMajority (single D h.large hγ) B.Q :=
  rows_witness_L17 (single D h.large hγ) B.Q B.span.le
    (by rw [Fintype.card_fin]; exact large_log h.pos)
    (matched h.pos hγ).2 (by rw [Fintype.card_fin,Fintype.card_fin]; exact (basis_price h hγ B).2)

theorem zero_record_L17 (n : ℕ) (hr : 16 ≤ r) (hγ : 0 < γ) :
    let W := single (0 : Mat n r) hr hγ
    let S := classes W
    let v := (r:ℝ) * samples r (risk r)
    (γ * Real.log 2 / (2*Real.log 7) * r ≤ S.ad ∧
      S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ 112 * γ * r) ∧
    v ≤ 56*r*L r ∧
    ∃ Q : Strategy W (Empty → ZMod 2), Q.width = 0 ∧ Q.Safe ∧ Q.Capped v ∧
      Q.fees ∈ (Limited.family W v).linear ∧ ∀ x b, Q.fees x b = W.w*v := by
  let W := single (0 : Mat n r) hr hγ
  have hr' : 1 ≤ r := by omega
  have hL : 8 * Real.log ((Fintype.card (Fin r):ℝ)+1) ≤ W.L := by
    rw [Fintype.card_fin]
    exact large_log hr'
  have hz : rowSpace (0 : Matrix Empty (Fin r) (ZMod 2)) ≤ rowSpace W.M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_⟩
    exact Empty.elim i
  obtain ⟨hv,hw,Q,_,hm,hs,hc,he,hf⟩ :=
    majority_rows W _ hz hL (matched hr' hγ).2
  simp only [Fintype.card_fin,Fintype.card_empty,Nat.cast_zero,mul_zero,zero_add]
    at hv hw hm hc he hf
  refine ⟨infimum_bounds (classes W) ?_ ((Limited.forget W _).2.2 he) ?_,
    hv,Q,hm,hs,hc,he,hf⟩
  · intro f hm'
    exact no_record_lower hr hγ f false ((presented W).ongoing f hm').some
  · apply (worst_le _).mpr
    intro x b
    rw [hf]
    exact hw

end
end PaperMath.Bridge
