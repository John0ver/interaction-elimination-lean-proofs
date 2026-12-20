module

public import PaperMath.Common.BridgeReportMixture

/-! H.7. Revealing independent tapes can only increase information. Prove the finite conditional bound and subadditivity. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report


variable {τ α U V : Type*} [Fintype τ] [Fintype α] [Fintype U] [Fintype V]
  {q : τ → ℝ} {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)

include hp in
theorem entropy_coarse (f : α → U) (g : α → V)
    (hf : ∀ x y, g x = g y → f x = f y) :
    finiteEntropy (marginal p f) ≤ finiteEntropy (marginal p g) := by
  apply (entropy_joint_ge hp f g).trans
  exact (entropy_eq_of_fibers p _ g fun x y => by
    rw [Prod.mk.injEq]
    exact ⟨And.right,fun h => ⟨hf x y h,h⟩⟩).le

include hp in
theorem weighted_le (hs : ∑ x, p x = 1) (f : α → U) (g : α → V) :
    weighted p f g ≤ finiteEntropy (marginal p g) := by
  have h := weighted_refinement hp (fun x => (le_refl (p x))) f
    (fun _ => ()) g (fun _ => ()) (fun _ _ => rfl)
  have he := entropy_eq_of_fibers p (fun x => ((),g x)) g (by simp)
  unfold weighted at *
  rw [conditional_entropy_identity hp (fun _ => ()) g,he] at h
  have hn : 0 ≤ finiteEntropy (marginal p (fun _ => ())) := by
    simp [finiteEntropy,marginal,hs]
  exact h.trans (sub_le_self _ hn)

include hp in
theorem entropy_subadd (hs : ∑ x, p x = 1) (f : α → U) (g : α → V) :
    finiteEntropy (marginal p (fun x => (f x,g x))) ≤
      finiteEntropy (marginal p f) + finiteEntropy (marginal p g) := by
  have h := weighted_le hp hs f g
  rw [weighted,conditional_entropy_identity hp] at h
  linarith

include hp in
theorem freeze_bound (hs : ∑ x, p x = 1) (hq : ∀ t, 0 ≤ q t) (ht : ∑ t, q t = 1)
    (g : τ × α → U) :
    Acquisition.information (law q p) Prod.snd g ≤
      (∑ t, q t * finiteEntropy (marginal p (fun x => g (t,x)))) / Real.log 2 := by
  have hn := law_nn q p hq hp
  have hu := weighted_refinement hn (fun x => le_refl (law q p x))
    (fun y => (y.1,g y)) g Prod.snd Prod.snd (fun _ _ => rfl)
  have hj := entropy_eq_of_fibers (law q p) (fun y => ((y.1,g y),y.2))
    (fun y => (y.1,y.2)) (by
      rintro ⟨a,x⟩ ⟨b,y⟩
      simp only [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,by rintro ⟨rfl,rfl⟩; simp⟩)
  have hx := law_weighted q p hs Prod.snd
  have he : marginal p (fun x => x) = p := by
    funext x
    simp [marginal]
  simp only [he,← Finset.sum_mul,ht,one_mul] at hx
  rw [Acquisition.information,law_snd q p ht,← law_weighted q p hs]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [weighted,conditional_entropy_identity hn,hj] at hu
  rw [weighted,conditional_entropy_identity hn] at hx
  rw [weighted,conditional_entropy_identity hn Prod.fst g]
  unfold weighted at hu
  linarith only [hu,hx]

end Report

end
end PaperMath.Bridge
