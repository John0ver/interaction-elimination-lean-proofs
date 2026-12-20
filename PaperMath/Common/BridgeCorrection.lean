module

public import PaperMath.Common.BridgeSingle
public import PaperMath.Theorem41

/-! Every realized correction lesson in J.2 has an actual private observation policy. Its fee agrees pointwise for both private bits. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol Fees
universe u
variable {ι : Type u} {ρ : Type*} [Fintype ι]

theorem realize_test {p : ι → ℝ} {δ : ℝ} {h t : ℕ}
    {H : Matrix (Fin h) ι (ZMod 2)} {s : Correction.Word (Fin h)} {E : Correction.Test ι}
    (he : Correction.Realized H t s p δ E) :
    ∃ P : Program ι (ι → ZMod 2), ∀ x, P.Gives p (observedBits x) (E.law x) E.output E.calls := by
  rcases he with ⟨z,_,rfl⟩ | ⟨hp,F,rfl⟩
  · refine ⟨Program.pure z,?_⟩
    intro x f
    rw [Program.pure_eval]
    change f z 0 = ∑ _ : ULift.{u} Unit, (1:ℝ) * f z 0
    simp
  · exact ⟨_,fun x => Program.corrected_gives (Correction.propose H t s) F hp x
      (Correction.sample (Fintype.card ι) t) (Correction.retries (Fintype.card ι))
      (Correction.fallback (Fintype.card ι) δ)⟩

theorem correction_member (W : Workflow ι ρ 1) (L : Correction.Lesson ι W.p W.δ)
    (hs : rowSpace L.H ≤ rowSpace W.M) (hr : L.Reliable) :
    (fun x _ => L.fee W.w W.γ x) ∈ (classes W).linear := by
  choose P hP using fun s => realize_test (L.realized s)
  have h (x : ι → ZMod 2) :
      (P (L.H.mulVec x)).eval W.p (observedBits x) (wrong x) ≤ W.δ := by
    rw [hP]
    have h' := hr x
    unfold Correction.Test.error at h'
    refine le_trans ?_ h'
    apply Finset.sum_le_sum
    intro u _
    by_cases he : (L.test (L.H.mulVec x)).output u = x <;>
      simp only [Correction.Lesson.atWord,wrong,he,ite_true,ite_false] <;> simp
  have hf : Single.price W L.H P = fun x _ => L.fee W.w W.γ x := by
    funext x b
    rw [Single.price,Fintype.card_fin,hP]
    rfl
  exact hf ▸ Single.member W L.H P hs h

end
end PaperMath.Bridge
