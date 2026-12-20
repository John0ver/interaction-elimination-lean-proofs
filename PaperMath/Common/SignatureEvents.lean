module

public import PaperMath.Common.SignatureCounting

/-! B.1–B.5 and B.20. Push the actual successful paths onto finite
signatures by erasing the submission contents and the deterministic speakers. -/
@[expose] public section
namespace PaperMath
noncomputable section
open MeasureTheory Filter Transcript.Protocol SignatureCounting
open scoped Classical

namespace Transcript.Protocol.Rules
variable {ι β T A E : Type*}

theorem valid_completed (P : Rules ι β T A E) (u : ℕ → β) (j : ℕ) (H L : History β)
    (hv : P.ValidScript u j H L) : completed (H ++ L) = j := by
  induction L generalizing H with
  | nil => simpa using (show completed H = j from hv)
  | cons a L ih =>
    refine (congrArg completed (List.append_assoc H [a] L)).symm.trans ?_
    cases a with
    | paid p b => exact ih (H ++ [.paid p b]) hv.2
    | submitted b => exact ih (H ++ [.submitted b]) hv.2.2

theorem chosen_completed (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (u : ℕ → β) (j n : ℕ) (w : ℕ → ι → Bool) (x : ι → Bool)
    (H : History β) (obs : List (ι × Bool))
    (he : P.finiteTrace a t e u j n w x = some (.chosen (u j) H obs)) :
    completed H = j := by
  have ht := (P.actualTrace_allOutputs a t e u j n [] [] (by simp [completed])).evaluate
    x w (.chosen (u j) H obs) he
  obtain ⟨script,hscript,hv,_⟩ := ht
  rw [hscript]
  exact P.valid_completed _ _ _ _ hv

end Transcript.Protocol.Rules

namespace Observation.Experiment
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

abbrev signed (x : ι → ZMod 2) (j : ℕ) (s : Word) : Set (Sample A E ι) :=
  X.P.successWithSignature (X.M.mulVec x) (X.answer x) j (observedBits x) s

def q (x : ι → ZMod 2) (s : Word) : ℝ := X.μ.real (X.signed x (m-1) s)

theorem q_nonneg (x : ι → ZMod 2) (s : Word) : 0 ≤ X.q x s := measureReal_nonneg

theorem measurable_signed (x : ι → ZMod 2) (j : ℕ) (s : Word) :
    MeasurableSet (X.signed x j s) :=
  X.P.measurableSet_successWithSignature X.measurable _ _ _ _ _

theorem signed_subset (x : ι → ZMod 2) (j : ℕ) (s : Word) :
    X.signed x j s ⊆ X.G x j :=
  X.P.successWithSignature_subset_completed _ _ _ _ _

theorem signed_disjoint (x : ι → ZMod 2) (j : ℕ) :
    Pairwise (fun s t => Disjoint (X.signed x j s) (X.signed x j t)) := by
  intro s t hne
  apply Set.disjoint_left.mpr
  intro z hs ht
  obtain ⟨H,obs,eh,es⟩ := (X.P.successWithSignature_iff _ _ _ _ _ _).mp hs
  obtain ⟨H',obs',eh',et⟩ := (X.P.successWithSignature_iff _ _ _ _ _ _).mp ht
  cases Option.some.inj (eh.symm.trans eh')
  exact hne (es.symm.trans et)

namespace Ledger
variable {X} (C : X.Ledger)

theorem successful_word (x : ι → ZMod 2) (hm : 0 < m) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → ∃ s ∈ words (C.paid x z) m, z ∈ X.signed x (m-1) s := by
  filter_upwards [C.records x] with z hz
  intro he
  obtain ⟨n,H,obs,ht,_⟩ := X.P.successTrace_witness _ _ _ _ z he
  have hH := X.P.chosen_completed _ _ _ _ _ _ _ _ H obs ht
  have hpaid := ((hz (m-1) le_rfl n H obs ht).2 rfl).2
  let L := H ++ [.submitted (X.answer x (m-1))]
  have hc : completed L = m := by
    rw [completed_submitted,hH]
    omega
  have hp : paidLength L = C.paid x z := by simpa [L,paidLength] using hpaid
  refine ⟨signature L,?_,n,H,obs,ht,rfl⟩
  simpa only [hp,hc] using signature_mem L

theorem successful_short (x : ι → ZMod 2) (hm : 0 < m) (ℓ : ℕ) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → C.paid x z ≤ ℓ →
      ∃ s ∈ shortWords ℓ m, z ∈ X.signed x (m-1) s := by
  filter_upwards [C.successful_word x hm] with z hz
  intro he hl
  obtain ⟨s,hs,hz'⟩ := hz he
  exact ⟨s,Finset.mem_biUnion.mpr ⟨C.paid x z,Finset.mem_range.mpr (by omega),hs⟩,hz'⟩

/-- A whole-chain success with no paid bit reaches the first correct
submission on the empty public script. This implication is only used to
lower-bound the probability of the larger first-stage event E₀. -/
theorem first_free (x : ι → ZMod 2) (hm : 0 < m) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → C.paid x z = 0 → z ∈ X.signed x 0 [.completion] := by
  filter_upwards [C.successful_word x hm] with z hz
  intro he hzero
  obtain ⟨s,hs,n,H,obs,ht,es⟩ := hz he
  rw [hzero,words,Finset.mem_singleton] at hs
  obtain ⟨L,reads,hd,_,_,hn,_⟩ := X.P.project_signed_trace _ _ _ _ (m-1) 0 (Nat.zero_le _)
    (fun _ => false) (fun _ _ _ _ => rfl) n _ _ H obs ht
  have hhead : List.replicate m SignatureEvent.completion =
      .completion :: List.replicate (m-1) .completion := by
    cases m with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  rw [es,hs,hhead] at hd
  simp [Rules.decodePrefix,completed] at hd
  subst L
  exact ⟨n,[],reads,hn,rfl⟩

end Ledger
end Observation.Experiment
end
end PaperMath
