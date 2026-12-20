module

public import PaperMath.Common.RankSimulation

/-! Proposition J.4 without any finite-expectation premise on
communication or on observations. The uniform expected count
is evaluated in the extended nonnegative reals. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open MeasureTheory Filter Advice
open scoped Classical ENNReal
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ A E 1} (C : X.Ledger) {δ : ℝ}

def readCount (x : ι → ZMod 2) (z : Transcript.Protocol.Sample A E ι) :=
  ∑ i, (C.queries x z i:ℝ)

def readExpectation (x : ι → ZMod 2) := ∫⁻ z, ENNReal.ofReal (C.readCount x z) ∂X.μ
def averageReads := (∑ x, C.readExpectation x) / Fintype.card (ι → ZMod 2)

theorem read_nonneg (x : ι → ZMod 2) : 0 ≤ᵐ[X.μ] C.readCount x :=
  Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem read_measurable (x : ι → ZMod 2) : Measurable (C.readCount x) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (C.measurable_count x i)

theorem finite_reads (h : ∀ x, C.readExpectation x ≠ ⊤) : C.FiniteReads := by
  intro x i
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (C.read_measurable x).aestronglyMeasurable (C.read_nonneg x)).mp (h x)
  refine hi.mono' ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (C.measurable_count x i)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Finset.single_le_sum (f := fun j => (C.queries x z j:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)

theorem average_eq (h : C.FiniteReads) :
    ENNReal.ofReal C.uniformReads = C.averageReads := by
  have he (x) : ENNReal.ofReal (∑ i, C.meanQueries x i) = C.readExpectation x := by
    have hi : Integrable (C.readCount x) X.μ := integrable_finsetSum _ fun i _ => h x i
    have hh : (∫ z, C.readCount x z ∂X.μ) = ∑ i, C.meanQueries x i :=
      integral_finsetSum _ fun i _ => h x i
    rw [← hh]
    exact ofReal_integral_eq_lintegral_ofReal hi (C.read_nonneg x)
  rw [uniformReads,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      Finset.sum_nonneg fun i _ => C.meanQueries_nonneg x i)]
  simp_rw [he]
  rfl

theorem appendix_J4 [Finite ρ] (hR : 16 ≤ Fintype.card ι)
    (he : δ ≤ 1/8) (hrisk : X.Reliable δ) :
    ENNReal.ofReal (target (Fintype.card ι) X.M.rank) ≤
      16*C.averageReads+1 := by
  by_cases h : ∀ x, C.readExpectation x ≠ ⊤
  · have hf := C.finite_reads h
    have hu := C.uniformReads_nonneg
    have hh := ENNReal.ofReal_le_ofReal (C.appendix_J44 hR he hrisk hf)
    rw [ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul (by norm_num),C.average_eq hf] at hh
    norm_num at hh
    exact hh
  · push Not at h
    obtain ⟨x,hx⟩ := h
    have hh : (∑ y, C.readExpectation y) = ⊤ := top_unique
      (hx.ge.trans (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ x)))
    rw [averageReads,hh,ENNReal.top_div_of_ne_top (by finiteness),
      ENNReal.mul_top (by norm_num),top_add]
    exact le_top

end
end PaperMath.Observation.Experiment.Ledger
