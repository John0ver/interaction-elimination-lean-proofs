module

public import PaperMath.Common.GraphAttempts

/-! Lemma L.6. Choose one public experiment for each possible label. The label fee is incurred once, with all reached proposal, verification and fallback observations in the same expectation. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Correction
variable {b g : ℕ} {H : Mat b r} {p : Fin r → ℝ} {δ w : ℝ}

theorem graph_test (hr : 16 ≤ r) (hg : 1 ≤ g) (hrk : H.rank = b) (hs : Distance H g)
    (hp : Noise p) (ha : Accurate H p δ) (hd : 0 < δ) (he : δ ≤ 1/8) (s : Bits b) :
    ∃ E : Test (Fin r), GraphTest H s p g δ E ∧
      (∀ u, (E.calls u:ℝ) ≤ hardCap r (Real.log (1/δ))) ∧
      ∀ x ∈ cell H s, E.error x ≤ δ ∧ E.mean x ≤ graphCharge r g (Real.log (1/δ)) := by
  by_cases hu : (cell H s).Subsingleton
  · obtain ⟨z,hz⟩ := label_nonempty H hrk s
    have hx : ∀ x ∈ cell H s, z = x := fun _ hy => hu hz hy
    have hl := Acquisition.log_eight hd he
    exact ⟨immediate z,Or.inl ⟨z,hz,hx,rfl⟩,
      (exact_test (t := 0) (p := p) s hx hd.le (graphCharge_nonneg hr g hl)
        (hardCap_nonneg hr hl)).2⟩
  obtain ⟨F⟩ := graph_verification hs hg hu hp hd he
  exact ⟨freshTest hp F,Or.inr ⟨hp,F,rfl⟩,fresh_cap hr hg hp hd he F,
    fresh_bounds hr hg hp hd he ha F⟩

structure Policy (H : Mat b r) (p : Fin r → ℝ) (g : ℕ) (δ : ℝ) where
  test : Bits b → Test (Fin r)
  realized : ∀ s, GraphTest H s p g δ (test s)

def Policy.fee (A : Policy H p g δ) (w γ : ℝ) (x : Bits r) :=
  γ * b + w * (A.test (H.mulVec x)).mean x

def Policy.Reliable (A : Policy H p g δ) : Prop :=
  ∀ x, (A.test (H.mulVec x)).error x ≤ δ

def Policy.Capped (A : Policy H p g δ) : Prop :=
  ∀ s u, ((A.test s).calls u:ℝ) ≤ hardCap r (Real.log (1/δ))

theorem appendix_L6 (hr : 16 ≤ r) (hg : 1 ≤ g) (hrk : H.rank = b) (hs : Distance H g)
    (hp : Noise p) (ha : Accurate H p δ) (hd : 0 < δ) (he : δ ≤ 1/8)
    (hw : 0 ≤ w) (γ : ℝ) :
    ∃ A : Policy H p g δ, A.Reliable ∧ A.Capped ∧
      ∀ x, A.fee w γ x ≤ γ * H.rank + w * graphCharge r g (Real.log (1/δ)) := by
  choose E hE hc hb using graph_test hr hg hrk hs hp ha hd he
  let A : Policy H p g δ := ⟨E,hE⟩
  have hx (x : Bits r) : x ∈ cell H (H.mulVec x) := rfl
  refine ⟨A,fun x => (hb _ x (hx x)).1,hc,?_⟩
  intro x
  rw [hrk]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _ x (hx x)).2 hw)

end
end PaperMath.Graph
