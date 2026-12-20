module

public import PaperMath.Appendix.AOffset

/-! The fixed-record ownership assertion in final PDF physical page 65:
an arbitrary decoder cannot recover a new linear form outside row(A). -/
@[expose] public section
namespace PaperMath
variable {K ι ρ : Type*} [Field K] [Fintype ι]

theorem mem_rowSpace_of_record_decoder (A : Matrix ρ ι K) (v : ι → K)
    (g : (ρ → K) → K) (hg : ∀ x, g (A.mulVec x) = dotProduct v x) :
    v ∈ rowSpace A := by
  rw [← orthogonal_orthogonal (rowSpace A)]
  apply (mem_orthogonal_iff _ _).mpr
  intro x hx
  have hk : A.mulVec x = 0 := by
    rw [orthogonal_rowSpace] at hx
    exact hx
  have h0 : g 0 = 0 := by simpa using hg 0
  have h : dotProduct v x = 0 := by rw [← hg x, hk, h0]
  simpa only [dotProduct_comm] using h

/-- Linear information recoverable from the fixed record is exactly its row
space, even when the proposed decoder is an arbitrary function. -/
theorem fixed_record_linear_information (A : Matrix ρ ι K) (v : ι → K) :
    (∃ g : (ρ → K) → K, ∀ x, g (A.mulVec x) = dotProduct v x) ↔ v ∈ rowSpace A := by
  constructor
  · rintro ⟨g, hg⟩
    exact mem_rowSpace_of_record_decoder A v g hg
  · intro hv
    obtain ⟨g, hg⟩ := exists_recordDecoder A hv
    exact ⟨g, hg⟩

/-- A visibly different value occurs at two worlds with identical expert record. -/
theorem exists_same_record_distinct_linear_value (A : Matrix ρ ι K) (v : ι → K)
    (hv : v ∉ rowSpace A) :
    ∃ x y : ι → K, A.mulVec x = A.mulVec y ∧ dotProduct v x ≠ dotProduct v y := by
  have hnot : v ∉ orthogonal (orthogonal (rowSpace A)) := by simpa using hv
  rw [mem_orthogonal_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx, hdot⟩ := hnot
  refine ⟨x, 0, ?_, ?_⟩
  · rw [orthogonal_rowSpace] at hx
    simpa using hx
  · simpa only [dotProduct_zero, dotProduct_comm] using hdot

end PaperMath
