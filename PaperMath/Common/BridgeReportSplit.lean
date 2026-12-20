module

public import PaperMath.Common.BridgeReportMass

/-! H.7. Split clipped entropy into its exact atoms and the remaining mass, including the empty word. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView FiniteConditioning TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (K : Archive)

def rest := clippedMass X K (keep K [])

theorem rest_mem : rest X K ∈ Set.Icc (0:ℝ) 1 := by
  have hp := marginal_nonneg (mix_nn X (clipped A m K)) (message X (clipped A m K))
  have hs := (marginal_sum (mix X (clipped A m K)) (message X (clipped A m K))).trans
    (mix_sum X (clipped A m K))
  exact ⟨hp _,(Finset.single_le_sum (fun u _ => hp u)
    (Finset.mem_univ (keep K []))).trans hs.le⟩

theorem split_shelf (f : ℝ → ℝ) :
    (∑ u, f (clippedMass X K u)) =
      f (rest X K) + ∑ B ∈ K.erase [], f (mass X B) := by
  let g := fun B => if B = [] then f (rest X K) else f (mass X B)
  have he (u : Shelf K) : f (clippedMass X K u) = g u.val := by
    by_cases h : u.val = []
    · have hm : u = keep K [] := by
        apply Subtype.ext
        by_cases hn : ([] : List Bool) ∈ K <;> simp [keep,h,hn]
      exact (congrArg (fun v => f (clippedMass X K v)) hm).trans
        (by rw [show g u.val = f (rest X K) by simp [g,h]]; rfl)
    · simp [g,h,clipped_exact X K u h]
  simp_rw [he]
  rw [Finset.sum_coe_sort]
  have hh : insert [] K = insert [] (K.erase []) := by ext; simp
  rw [hh,Finset.sum_insert (Finset.notMem_erase _ _)]
  refine congrArg₂ (· + ·) (by simp [g]) (Finset.sum_congr rfl ?_)
  intro B hB
  exact ite_eq_right (Finset.mem_erase.mp hB).1

theorem rest_eq (h : ([] : List Bool) ∈ K) :
    rest X K = 1 - (∑ B ∈ K, mass X B) + mass X [] := by
  have hs := (marginal_sum (mix X (clipped A m K)) (message X (clipped A m K))).trans
    (mix_sum X (clipped A m K))
  have ht := split_shelf X K id
  simp only [id_eq] at ht
  change (∑ u, clippedMass X K u) = 1 at hs
  rw [hs] at ht
  linarith only [ht,K.sum_erase_add (mass X) h]

theorem total_eq (h : ([] : List Bool) ∈ K) :
    totalH X (clipped A m K) =
      Real.negMulLog (rest X K) + ((∑ B ∈ K, content X B) - content X []) := by
  rw [← K.sum_erase_add (content X) h,add_sub_cancel_right]
  exact split_shelf X K Real.negMulLog

end Report

end
end PaperMath.Bridge
