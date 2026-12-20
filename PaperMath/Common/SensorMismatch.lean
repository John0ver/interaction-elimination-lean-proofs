module

public import PaperMath.Common.TranscriptNoise

/-! F.6. A fair independent bit sequence first differs from any fixed sequence at an almost surely finite position with the exact geometric law. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open MeasureTheory FiniteProductLaw TranscriptNoise


def fair : Measure (ℕ → Bool) := streamLaw (fun _ : Bool => (1:ℝ)/2)
  (by intro; norm_num) (by simp)
instance fair_prob : IsProbabilityMeasure fair := by unfold fair; infer_instance

/-- The first n bits match. The next one is different. -/
def mismatch (v : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  initialSegment (n+1) ⁻¹' {fun i => if i.val = n then !(v n) else v i.val}

theorem measurable_mismatch (v : ℕ → Bool) (n : ℕ) : MeasurableSet (mismatch v n) :=
  measurable_prefix _ (measurableSet_singleton _)

theorem mismatch_mass (v : ℕ → Bool) (n : ℕ) :
    fair (mismatch v n) = ENNReal.ofReal ((1/2:ℝ)^(n+1)) := by
  have hh : fair.real (mismatch v n) = (1/2:ℝ)^(n+1) := by
    unfold fair mismatch
    rw [measureReal_def,stream_cylinder,← measureReal_def,pathMeasure_singleton_real]
    simp [FiniteProductLaw.weight]
  rw [← hh,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem first_change (v : ℕ → Bool) (w : ℕ → Bool) (n : ℕ) :
    w ∈ mismatch v n ↔ (∀ j < n, w j = v j) ∧ w n ≠ v n := by
  change (initialSegment (n+1) w = _) ↔ _
  constructor
  · intro h
    constructor
    · intro j hj
      simpa [initialSegment,hj.ne] using congrFun h ⟨j,by omega⟩
    · have he : w n = !(v n) := by simpa [initialSegment] using congrFun h (Fin.last n)
      simp [he]
  · rintro ⟨he,hn⟩
    funext i
    show w i.val = _
    split
    · rename_i hi
      rw [hi]
      cases ha : w n <;> cases hb : v n <;> simp_all
    · exact he i.val (by omega)

theorem mismatch_disjoint (v : ℕ → Bool) :
    Pairwise (Function.onFun Disjoint (mismatch v)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  intro w hn hm
  rw [first_change] at hn hm
  rcases h.lt_or_gt with lt | gt
  · exact hn.2 (hm.1 n lt)
  · exact hm.2 (hn.1 m gt)

theorem almost_sure_mismatch (v : ℕ → Bool) : ∀ᵐ w ∂fair, ∃ n, w ∈ mismatch v n := by
  have h : HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)) 1 := by
    have hi := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right (1/2)
    norm_num at hi
    simpa only [pow_succ] using hi
  have ha : {w | ∃ n, w ∈ mismatch v n} = ⋃ n, mismatch v n := by ext; simp
  apply (ae_iff_measure_eq (by rw [ha]; exact (MeasurableSet.iUnion
    (measurable_mismatch v)).nullMeasurableSet)).mpr
  rw [ha,measure_univ,measure_iUnion (mismatch_disjoint v) (measurable_mismatch v)]
  simp_rw [mismatch_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (by intro n; positivity) h.summable,h.tsum_eq,ENNReal.ofReal_one]

end
end PaperMath.Sensors.Coupling
