module

public import PaperMath.Common.BridgeICodeCost

/-! I.5–I.6. A price- and noise-uniform one-block comparison at actual infima, from the prescribed record, acquisition positivity and the coordinate lower bound. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees FixedLesson BCH Masked LinearStageExecution CoordinateRecord


namespace CodeCase
variable {r d : ℕ} {κ : Type*}
variable (B : Data r) {C : Code r} (hd : C.Minimum d)
  (hreg : D2.Regime C.single Masked.stage B.δ)
  (hp : B.γ/2 ≤ B.w * Real.log (1/B.δ)) (hp' : B.w * Real.log (1/B.δ) ≤ 2*B.γ)

include hd hreg hp' in
theorem actual_I5 :
    let S := classes (job B C.H)
    0 < S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    S.lin ≤ C.directFee d B.δ B.w B.γ ∧
    C.directFee d B.δ B.w B.γ ≤ constant * B.γ * residualScale r := by
  obtain ⟨P,hP,_,hQ⟩ := fixed_fee B hd hreg
  have he := small_risk B hd hreg
  let a := (Fintype.card (Pos 1 r):ℝ)/4 * min B.γ B.w
  have ha : 0 < a := by
    have hw := B.wpos
    have hg := B.γpos
    have hr := B.large
    unfold a
    rw [Masked.card,one_mul]
    positivity
  have h (f : Profile (Pos 1 r)) (Z : (job B C.H).Presentation.{0,0} f false) :
      a ≤ worst f := (Z.acquisition he).2
  obtain ⟨h1,h2,h3,h4⟩ := bounds h hP.member hQ
  exact ⟨ha.trans_le h1,h2,h3,h4,
    Code.fee_estimate hd B.large B.wpos.le B.γpos.le hp' hreg⟩

variable {S : Finset (Fin r)} {H : Matrix κ (Fin r) (ZMod 2)}
  (he : rowSpace H = coordinateSpace (S : Set (Fin r)))

include he hp in
theorem coordinate_charge (hδ : B.δ ≤ 1/8) :
    7 * B.γ / (32 * Real.log 7) * ((r-S.card:ℕ):ℝ) ≤ (classes (job B H)).ad := by
  apply Fees.lower (available _ hδ).2.2
  intro f hf
  obtain ⟨Z⟩ := (presented (job B H)).ongoing f hf
  have h := Z.coordinate_lower (repeated_reads he) hδ hp
  change 7 * B.γ / (32 * Real.log 7) *
    ((Fintype.card (Pos 1 r) - (repeated 1 S).card:ℕ):ℝ) ≤ worst f at h
  rwa [Masked.card,repeated_card,one_mul,one_mul] at h

include he hp in
theorem coordinate_linear (hδ : B.δ ≤ 1/8) (hh : 2 * S.card ≤ r) :
    coordConstant * B.γ * ((1:ℝ)*r) ≤ (classes (job B H)).ad := by
  apply le_trans _ (coordinate_charge B hp he hδ)
  have ht : (r:ℝ) ≤ 2 * ((r-S.card:ℕ):ℝ) := by exact_mod_cast (by omega : r ≤ 2*(r-S.card))
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  unfold coordConstant
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht B.γpos.le]

include hd hreg hp hp' he in
theorem independent_ratio (hs : S.card = C.h) (hr : 256 ≤ r) :
    ratioConstant * separation r ≤ (classes (job B H)).ad / (classes (job B C.H)).ad := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := actual_I5 B hd hreg hp'
  have hh : 2*S.card ≤ r := hs.symm ▸ (C.appendix_F32 hr).2.le
  apply (le_div_iff₀ h0).mpr
  apply ratio_bound (m := 1) (r := r) (γ := B.γ) (by omega)
  · simpa only [Nat.cast_one] using coordinate_linear B hp he (small_risk B hd hreg) hh
  simpa only [Nat.cast_one,one_mul] using h1.trans (h2.trans (h3.trans h4))
end CodeCase

end
end PaperMath.Bridge
