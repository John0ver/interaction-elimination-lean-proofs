module

public import PaperMath.Common.BridgeLimitedCorrection
public import PaperMath.Appendix.J1

/-! J.4 and J.8. The same legal lesson at each full-row-rank matrix realizes the expected charge and the sharper pathwise observation bound. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Complete JIsolation Correction Observation 
variable {R t h : ℕ} {ρ : Type*}

namespace Full
variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {δ : ℝ} {τ : ℝ}

theorem sharp_nonneg (hr : 16 ≤ R) (ht : 1 ≤ t) (hu : 2*t ≤ R)
    (hτ : 0 ≤ τ) {L : ℝ} (hL : 2 ≤ L) : 0 ≤ sharp R t τ L := by
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hl : 0 ≤ L := by linarith
  have h1 := Real.log_nonneg hr'
  have h2 : 0 ≤ Real.log ((R:ℝ)/t) := Real.log_nonneg ((one_le_div ht').mpr (by exact_mod_cast (show t ≤ R by omega)))
  have h3 := Real.log_nonneg (show 1 ≤ 2 + τ*L by linarith [mul_nonneg hτ hl])
  unfold sharp visitBound
  positivity

theorem realized_sharp {H : Matrix (Fin h) ι (ZMod 2)} (hs : Separated H t)
    (hR : 16 ≤ Fintype.card ι) (ht : 1 ≤ t) (hu : 2*t ≤ Fintype.card ι)
    (hd : 0 < δ) (he : δ ≤ 1/8) (s : Correction.Word (Fin h)) (E : Correction.Test ι)
    (hE : Realized H t s p δ E) :
    ∀ u, (E.calls u : ℝ) ≤ sharp (Fintype.card ι) t
      (Fintype.card ι / ((2*t+1:ℕ):ℝ)) (Real.log (1/δ)) := by
  rcases hE with ⟨z,_,rfl⟩ | ⟨hp,F,rfl⟩
  · intro u
    exact (show ((immediate z).calls u:ℝ) = 0 by simp [immediate]).le.trans
      (sharp_nonneg hR ht hu (by positivity) (Acquisition.log_eight hd he))
  · intro u
    exact appendix_J8 (propose H t s) F (uniform_tau hs s) (by positivity) hR ht hu hd he u

theorem lemma_J1 (W : Workflow ι ρ 1) (hm : rowSpace W.M = ⊤)
    {H : Matrix (Fin h) ι (ZMod 2)} (hr : H.rank = h) (hs : Separated H t)
    (ht : 1 ≤ t) (hu : 2*t ≤ Fintype.card ι) (he : W.δ ≤ 1/8) :
    let n := Fintype.card ι
    let cap := sharp n t (n / ((2*t+1:ℕ):ℝ)) W.L
    cap ≤ hardCap n W.L ∧
    ∃ P : Correction.Lesson ι W.p W.δ, P.bits = h ∧ HEq P.H H ∧ P.radius = t ∧
      P.Reliable ∧ P.Capped cap ∧
      (fun x _ => P.fee W.w W.γ x) ∈ (Limited.family W cap).linear ∧
      ∀ x, P.fee W.w W.γ x ≤ W.γ*h + W.w * charge n t W.L := by
  intro n cap
  have hR := W.large
  have hL : 2 ≤ W.L := Acquisition.log_eight W.δpos he
  have htr : (n:ℝ) / ((2*t+1:ℕ):ℝ) ≤ n :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ 2*t+1 by omega))
  refine ⟨sharp_le hR ht (by positivity) htr hL,?_⟩
  choose E hE _hc hperf using fun s => corrected_test hr hs s W.noise hR ht hu W.δpos he
  let P : Correction.Lesson ι W.p W.δ := ⟨h,H,hr,t,E,hE⟩
  have hx (x : Correction.Word ι) : x ∈ cell H (H.mulVec x) := rfl
  have hrel : P.Reliable := fun x => (hperf _ x (hx x)).1
  have hcap : P.Capped cap :=
    fun s => realized_sharp hs hR ht hu W.δpos he s (E s) (hE s)
  have hc : 0 ≤ cap := sharp_nonneg hR ht hu (by positivity) hL
  exact ⟨P,rfl,HEq.rfl,rfl,hrel,hcap,Limited.correction W P (by rw [hm]; exact le_top)
    hrel hc hcap,fun x => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hperf _ x (hx x)).2 W.wpos.le)⟩
end Full

end
end PaperMath.Bridge
