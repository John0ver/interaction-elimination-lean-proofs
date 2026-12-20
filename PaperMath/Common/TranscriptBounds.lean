module

public import PaperMath.Common.TranscriptSignature

/-! Elementary bounds on the expectation of a function of an observable
record in a finite tree. The bounds use the exact response law. -/
@[expose] public section
namespace PaperMath.Transcript
noncomputable section
open scoped Classical
namespace QueryTree
variable {ι β : Type*} {p : ι → ℝ}

def mean (p : ι → ℝ) (x : ι → Bool) (tree : QueryTree ι β) (f : Option β → ℝ) : ℝ :=
  tree.expect p x (fun r => f (tree.answer r))

theorem mean_terminal (p : ι → ℝ) (x : ι → Bool) (v : Option β) (f : Option β → ℝ) :
    mean p x (.terminal v) f = f v := by rw [mean,expect_terminal]; rfl

theorem mean_query (p : ι → ℝ) (x : ι → Bool) (i : ι) (next : Bool → QueryTree ι β)
    (f : Option β → ℝ) :
    mean p x (.query i next) f =
      ∑ b, responseMass (p i) (x i) b * mean p x (next b) f := by
  rw [mean,expect_query]
  rfl

theorem mean_le (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (tree : QueryTree ι β) (f : Option β → ℝ) (c : ℝ)
    (hf : ∀ r, f (tree.answer r) ≤ c) : mean p x tree f ≤ c :=
  (tree.expect_mono hp hp' x (g := fun _ => c) hf).trans_eq (tree.expect_const p x c)

theorem mean_nonneg (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (tree : QueryTree ι β) (f : Option β → ℝ)
    (hf : ∀ b, 0 ≤ f b) : 0 ≤ mean p x tree f :=
  tree.expect_nonneg hp hp' x _ (fun _ => hf _)

theorem mean_mono (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (tree : QueryTree ι β) (f g : Option β → ℝ)
    (hfg : ∀ b, f b ≤ g b) : mean p x tree f ≤ mean p x tree g :=
  tree.expect_mono hp hp' x (fun _ => hfg _)

end QueryTree
end
end PaperMath.Transcript
