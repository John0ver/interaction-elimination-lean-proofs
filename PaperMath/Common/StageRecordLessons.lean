module

public import PaperMath.Common.GeometricInitialLesson
public import PaperMath.Common.ResidualRationalCertificate
public import PaperMath.Appendix.AOffset
public import PaperMath.Appendix.AConfidence

/-! The initial labels in D.2 are functions of the expert's record alone.
The later decoder uses only those labels and a previously submitted prefix. -/
@[expose] public section
namespace PaperMath
noncomputable section
open scoped Classical

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] {m : ℕ}

/-- One public block's record-only initial message and its prefix decoder. -/
structure StageRecordLesson (A : Matrix ρ ι (ZMod 2))
    (stage : ι → Fin m) (j : Fin m) where
  bits : ℕ
  encode : (ρ → ZMod 2) → (Fin bits → ZMod 2)
  decode : (Fin bits → ZMod 2) → (ι → ZMod 2) →
    Set ({i // (stage i).val = j.val} → ZMod 2)
  bit_bound : (bits : ℝ) ≤ 10 * geometricF (stageKnowledge (rowSpace A) stage j.val)
  prefix_invariant : ∀ label y y',
    (∀ i, (stage i).val < j.val → y i = y' i) → decode label y = decode label y'
  contains : ∀ x y, (∀ i, (stage i).val < j.val → y i = x i) →
    currentRestriction stage j.val x ∈ decode (encode (A.mulVec x)) y
  certificate_bound : ∀ label y z, z ∈ decode label y →
    tau z (decode label y) ≤ 2 * geometricF (stageKnowledge (rowSpace A) stage j.val)

omit [Fintype ρ] in
/-- The actual stage space has an independent row matrix whose values are
linear functions of the expert record, with an offset fixed by the prefix. -/
theorem exists_stage_record_matrix (A : Matrix ρ ι (ZMod 2))
    (stage : ι → Fin m) (j : Fin m) :
    ∃ Q : Matrix (Fin (Module.finrank (ZMod 2)
        (stageKnowledge (rowSpace A) stage j.val)))
        {i // (stage i).val = j.val} (ZMod 2),
      Q.rank = Fintype.card (Fin (Module.finrank (ZMod 2)
        (stageKnowledge (rowSpace A) stage j.val))) ∧
      rowSpace Q = stageKnowledge (rowSpace A) stage j.val ∧
      ∃ record : (ρ → ZMod 2) →ₗ[ZMod 2]
          (Fin (Module.finrank (ZMod 2) (stageKnowledge (rowSpace A) stage j.val)) → ZMod 2),
      ∃ offset : (ι → ZMod 2) →
          (Fin (Module.finrank (ZMod 2) (stageKnowledge (rowSpace A) stage j.val)) → ZMod 2),
        (∀ x, record (A.mulVec x) = Q.mulVec (currentRestriction stage j.val x) + offset x) ∧
        (∀ x y, (∀ i, (stage i).val < j.val → y i = x i) → offset y = offset x) := by
  let W := stageKnowledge (rowSpace A) stage j.val
  obtain ⟨Q, _, hQW, hQr⟩ := exists_independent_row_matrix W
  have hrow (k : Fin (Module.finrank (ZMod 2) W)) : Q.row k ∈ W := by
    exact hQW.le (Submodule.subset_span ⟨k, rfl⟩)
  have hlift (k : Fin (Module.finrank (ZMod 2) W)) :
      ∃ v ∈ prefixKnowledge (rowSpace A) stage (j.val + 1),
        currentRestriction stage j.val v = Q.row k := hrow k
  choose v hv hvQ using hlift
  choose dec hdec using fun k => exists_recordDecoder A (hv k).1
  let record : (ρ → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    LinearMap.pi dec
  let offset := fun x k => pastContribution stage j.val (v k) x
  refine ⟨Q, by simpa using hQr, hQW, record, offset, ?_, ?_⟩
  · intro x
    funext k
    change dec k (A.mulVec x) = dotProduct (Q.row k) (currentRestriction stage j.val x) + _
    rw [hdec k, lifted_value_split stage j.val (hv k).2, hvQ k, add_comm]
  · intro x y hprefix
    funext k
    exact pastContribution_eq_of_prefix_eq stage j.val (v k) x y hprefix

omit [Fintype ρ] in
/-- D.1 applied to every genuine stage matrix, retaining the information
restriction on the initial encoder and the correctness condition on decoding. -/
theorem exists_stageRecordLesson (A : Matrix ρ ι (ZMod 2))
    (stage : ι → Fin m) (j : Fin m) (hr : 1 ≤ stageWidth stage j) :
    Nonempty (StageRecordLesson A stage j) := by
  obtain ⟨Q, hQr, hQW, rec, off, hrec, hoff⟩ := exists_stage_record_matrix A stage j
  obtain ⟨B, hB, enc, dec, hcontains, hcert⟩ := geometric_initial_lesson Q hQr hr
  rw [hQW] at hB hcert
  refine ⟨{ bits := B
            encode := fun t => enc (rec t)
            decode := fun label y => dec label (off y)
            bit_bound := hB
            prefix_invariant := ?_
            contains := ?_
            certificate_bound := fun label y z hz => hcert label (off y) z hz }⟩
  · intro label y y' hy
    rw [hoff y' y hy]
  · intro x y hy
    rw [hrec, hoff x y hy]
    exact hcontains _ _

omit [Fintype ρ] in
/-- All messages may be sent before any observations, in public block order;
their total bit length is at most ten times the geometric workflow sum. -/
theorem exists_initial_stage_lessons (A : Matrix ρ ι (ZMod 2))
    (stage : ι → Fin m) (hr : ∀ j, 1 ≤ stageWidth stage j) :
    ∃ lessons : ∀ j, StageRecordLesson A stage j,
      ((∑ j, (lessons j).bits : ℕ) : ℝ) ≤ 10 * workflowPhi A stage := by
  let lessons := fun j => Classical.choice (exists_stageRecordLesson A stage j (hr j))
  refine ⟨lessons, ?_⟩
  rw [Nat.cast_sum, workflowPhi, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => (lessons j).bit_bound)

end
end PaperMath
