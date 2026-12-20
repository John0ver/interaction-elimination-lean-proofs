module

public import PaperMath.Common.UninformedTransfer

/-! Counting a family of counterfactual experiments by a pathwise
cover. The choices need not be independent and the selected index
need not be measurable. Only the original and fixed tree laws enter. -/
@[expose] public section
namespace PaperMath.Transcript.QueryTree
noncomputable section
open MeasureTheory TranscriptNoise
open scoped Classical
variable {ι β : Type*} [Fintype ι] {p : ι → ℝ}

theorem eval_integrable (x : ι → Bool) (T : QueryTree ι β)
    (g : Option β → ℝ) (hb : ∀ v, |g v| ≤ 1)
    (ν : Measure (ℕ → ι → Bool)) [IsFiniteMeasure ν] :
    Integrable (fun w => g (T.evaluate x w)) ν := by
  apply (integrable_const (1:ℝ)).mono'
  · simp_rw [← realizeStream_eq_evaluate]
    exact ((measurable_of_countable (fun u : Fin T.depth → (ι → Bool) =>
      g (T.realizeFinite x T.depth u))).comp (measurable_prefix T.depth)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using hb (T.evaluate x w)

theorem eval_integral (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (x : ι → Bool) (T : QueryTree ι β) (g : Option β → ℝ) :
    (∫ w, g (T.evaluate x w) ∂streamLaw (vectorWeight p)
      (vectorWeight_nonneg hp hp') (vectorWeight_sum p)) = T.mean p x g := by
  simp_rw [← realizeStream_eq_evaluate]
  exact realizeStream_integral hp hp' x T g

theorem mean_union {κ : Type*} [Fintype κ]
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (x : ι → Bool)
    (T : QueryTree ι β) (F : κ → QueryTree ι β)
    (g : Option β → ℝ) (hb : ∀ v, |g v| ≤ 1) (hn : ∀ v, 0 ≤ g v)
    (h : ∀ w, g (T.evaluate x w) ≠ 0 → ∃ i, (F i).evaluate x w = T.evaluate x w) :
    T.mean p x g ≤ ∑ i, (F i).mean p x g := by
  let ν := streamLaw (vectorWeight p) (vectorWeight_nonneg hp hp') (vectorWeight_sum p)
  have he (Q : QueryTree ι β) : Q.mean p x g = ∫ w, g (Q.evaluate x w) ∂ν :=
    (eval_integral hp hp' x Q g).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => eval_integrable x (F i) g hb ν)]
  apply integral_mono (eval_integrable x T g hb ν)
    (integrable_finsetSum _ (fun i _ => eval_integrable x (F i) g hb ν))
  intro w
  dsimp only
  by_cases hz : g (T.evaluate x w) = 0
  · rw [hz]
    exact Finset.sum_nonneg fun _ _ => hn _
  obtain ⟨i,hi⟩ := h w hz
  rw [← hi]
  exact Finset.single_le_sum (f := fun k => g ((F k).evaluate x w))
    (fun _ _ => hn _) (Finset.mem_univ i)

end
end PaperMath.Transcript.QueryTree
