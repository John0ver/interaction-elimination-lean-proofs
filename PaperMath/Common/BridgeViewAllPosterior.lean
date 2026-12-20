module

public import PaperMath.Common.BridgeViewAllStep

/-! Average the full endpoint payoff under the actual conditional law and integrate over all openings. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

namespace EndView

variable {M : ℝ} (F : Fin m → Pay ι M) (k : ℕ)

def sample (t : A × E) (i : Fin m) (q : State ι) (x : Word ι) :=
    avg X t x i.val k q.1 q.2 (F i).g

def view (v : Point A E ι m) :=
    ∫ y, sample X F k v.1.1 v.2.1 (state X v.1 v.2.1 v.2.2) y ∂law (key X v.1 v.2.1) v.2.2

theorem view_measurable : Measurable (view X F k) := by
  apply measurable_from_prod_countable_left
  rintro ⟨i,u⟩
  apply by_table X i
  intro r
  let q := (r u).getD (List.replicate i.val (.submitted (0,false)),[])
  refine ⟨fun z => ∑ y, FiniteConditioning.conditional prior (tableKey X i r) id
    (tableKey X i r u) y * sample X F k z.1 i q y,?_,?_⟩
  · exact Finset.measurable_sum _ fun y _ => measurable_const.mul
      ((avg_measurable X y i.val k q.1 q.2 (F i).g).comp measurable_fst)
  intro z hz
  change (∫ y, sample X F k z.1 i (state X z i u) y ∂law (key X z i) u) = _
  rw [integrate_law,table_key X i z r hz]
  have h : arrival X z u i.val = r u := congrFun hz u
  simp only [state,h,q]

theorem view_bounds (v : Point A E ι m) :
    0 ≤ view X F k v ∧ view X F k v ≤ M := by
  have h (y) :
      0 ≤ sample X F k v.1.1 v.2.1 (state X v.1 v.2.1 v.2.2) y ∧
      sample X F k v.1.1 v.2.1 (state X v.1 v.2.1 v.2.2) y ≤ M :=
    avg_bounds X _ _ _ _ _ _ _ (F _).bounds
  unfold view
  refine ⟨integral_nonneg fun y => (h y).1,?_⟩
  apply (integral_mono Integrable.of_finite (integrable_const M) (fun y => (h y).2)).trans_eq
  rw [integral_const,probReal_univ,one_smul]

theorem view_int : Integrable (view X F k) (views X) := by
  refine (integrable_const M).mono' (view_measurable X F k).aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (view_bounds X F k v).1]
    exact (view_bounds X F k v).2

theorem view_mix (z : Sample A E ι) :
    mix X (view X F k) z = ∑ i : Fin m, ∑ y, prior y * seen X y i.val (F i) k z := by
  apply Finset.sum_congr rfl
  intro i _
  apply (disintegrate X z i (sample X F k z.1 i)).trans
  apply Finset.sum_congr rfl
  intro y _
  cases h : arrival X z y i.val with
  | none => simp [weight,seen,h]
  | some q =>
    rw [state_eq X z i y h]
    simp [seen,h,weight,sample]

theorem view_integral :
    (∫ v, view X F k v ∂views X) =
      ∑ i : Fin m, ∑ y, prior y * ∫ z, seen X y i.val (F i) k z ∂X.μ := by
  have h (i : Fin m) (y) := (seen_int X y i.val (F i) k).const_mul (prior y)
  rw [integral_views X _ (view_int X F k)]
  simp only [view_mix]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun y _ => h i y]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun y _ => h i y]
  simp only [integral_const_mul]

theorem view_inc {N : ℝ} (G : Fin m → Pay ι N) (l : ℕ) (h : k ≤ l)
    (hg : ∀ i q, (F i).g q ≤ (G i).g q) (v : Point A E ι m) :
    view X F k v ≤ view X G l v := by
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro y
  apply le_trans (avg_mono X v.1.1 y v.2.1.val (F v.2.1) _ _ h)
  apply mean_mono X.nonnegative X.le_one
  intro r
  cases r with
  | none => exact le_rfl
  | some q => simp only [test]; split
              · exact hg _ _
              · exact le_rfl

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
