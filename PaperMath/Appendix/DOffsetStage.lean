module

public import PaperMath.Appendix.DOffsetExecution
public import PaperMath.Common.FiniteCellExecution

/-! The complete C.2 execution for each decoded cell of the worked D example.
Fresh proposals, rejected candidates, finite retries and fallback are included. -/
@[expose] public section
namespace PaperMath
namespace OffsetExample
noncomputable section
open scoped Classical

/-- A single public rule is fixed for each (label, earlier submitted bit),
and works for every current truth in its decoded cell. -/
theorem decoded_stage_execution (ell a : ZMod 2) (p : Fin 3 → ℝ)
    (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    {delta : ℝ} (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    Nonempty (FiniteCellExecution (decode ell a) (delta / (m : ℝ))
      (FiniteCellExecution.callBound 3 R 3 (Real.log (1 / delta)))) := by
  apply FiniteCellExecution.exists_of_uniform_tau (decode ell a)
    (Set.not_subsingleton_iff.mp (decode_not_subsingleton ell a)).nonempty
    p hp hR hm hmR (by simpa using (show 3 ≤ R by omega)) hd hL
  exact fun z hz => decoded_tau_le_three ell a z hz

/-- The concrete source world is covered by the same complete finite rule;
the rule itself receives only the public label, known offset and observations. -/
theorem concrete_full_stage (p : Fin 3 → ℝ) (hp : ∀ i, 1 / 8 ≤ p i ∧ p i ≤ 3 / 8)
    {R m : ℕ} (hR : 16 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    {delta : ℝ} (hd : 0 < delta)
    (hL : Real.log ((R : ℝ) + 1) ≤ Real.log (1 / delta)) :
    ∃ E : FiniteCellExecution (decode 0 1) (delta / (m : ℝ))
        (FiniteCellExecution.callBound 3 R 3 (Real.log (1 / delta))),
      (∑ s : E.Sample, E.law ![1,0,1] s * if E.output s = ![1,0,1] then 0 else 1) ≤
          delta / (m : ℝ) ∧
      (∑ s : E.Sample, E.law ![1,0,1] s * (E.calls s : ℝ)) ≤
        FiniteCellExecution.callBound 3 R 3 (Real.log (1 / delta)) := by
  obtain ⟨E⟩ := decoded_stage_execution 0 1 p hp hR hm hmR hd hL
  have hx : (![1,0,1] : BinaryWord 3) ∈ decode 0 1 := by
    simp only [decode, Set.mem_ofPred_eq]
    decide
  exact ⟨E, E.risk _ hx, E.expected_calls _ hx⟩

end
end OffsetExample
end PaperMath
