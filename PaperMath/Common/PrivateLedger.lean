module

public import PaperMath.Common.PrivateStop
public import PaperMath.Common.PrivateLaw
public import PaperMath.Common.PrivateRecord

/-! When the record vanishes, replay preserves every success and the entire stopped read sequence. Construct the ledger on the product probability space. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]

variable (X : Experiment ι ρ A E m)

theorem success (hM : X.M = 0) (x : ι → ZMod 2) (j : ℕ) :
    old ⁻¹' X.G x j ⊆ (localExperiment X).G x j := by
  rintro ⟨⟨z,⟨⟩⟩,w⟩ h
  change (z,w) ∈ X.G x j at h
  rw [← X.solo_success hM] at h
  obtain ⟨n,H,o,he⟩ := h
  obtain ⟨k,L,hk⟩ := transfer (observedBits x) X.P 0 z _ (X.answer x)
    X.localQueries j n [] [] [] w rfl (start _ _) he
  refine ⟨k,?_⟩
  rw [← Rules.finiteTrace_erase]
  have ht : (localExperiment X).P.finiteTrace z ((localExperiment X).M.mulVec x) ()
      ((localExperiment X).answer x) j k w (observedBits x) =
      some (.chosen ((localExperiment X).answer x j) L o) := by
    change (localExperiment X).P.finiteTrace z (X.M.mulVec x) () _ _ _ _ _ = _
    rw [hM,Matrix.zero_mulVec]
    exact hk
  rw [ht]
  rfl

theorem reliable (hM : X.M = 0) {δ : ℝ} (hr : X.Reliable δ) :
    (localExperiment X).Reliable δ := by
  intro x
  have h := (preserves X).measureReal_preimage (X.measurable_G x (m-1)).compl.nullMeasurableSet
  exact (measureReal_mono (Set.compl_subset_compl.mpr (success X hM x (m-1)))).trans
    (h.le.trans (hr x))

variable {X} (C : X.Ledger)

def Ends : Prop := ∀ x, ∀ᵐ z ∂X.μ, ∃ H, endpoint C x z H

theorem end_record (hm : X.M = 0) (h : Ends C) (x : ι → ZMod 2) :
    ∀ᵐ z ∂(localExperiment X).μ, ∃ k H, paidLength H = 0 ∧
      Path.stop (observedBits x) (localExperiment X).P z.1.1 (X.M.mulVec x) z.1.2
        (X.answer x) (m-1) k [] [] z.2 = some (H,C.reads x (old z)) := by
  filter_upwards [lift_ae X (h x)] with z hz
  obtain ⟨K,_,n,he⟩ := hz
  rw [hm,Matrix.zero_mulVec] at he ⊢
  obtain ⟨k,L,hk,hl⟩ := terminates (observedBits x) X.P 0 (old z).1 _ (X.answer x)
    X.localQueries (m-1) n [] [] [] z.2 rfl (start _ _) he
  exact ⟨k,L,hl,hk⟩

def ledger (hm : X.M = 0) (h : Ends C) : (localExperiment X).Ledger where
  reads x z := C.reads x (old z)
  paid _ _ := 0
  measurable_count x i := (C.measurable_count x i).comp (preserves X).measurable
  measurable_paid _ := measurable_const
  records x := by
    filter_upwards [end_record C hm h x] with z hz
    obtain ⟨k,K,hK,hk⟩ := hz
    intro j hj n L v he
    obtain ⟨hp,ht⟩ := path_record (observedBits x) (localExperiment X).P z.1.1
      (X.M.mulVec x) z.1.2 (X.answer x) (m-1) k [] [] z.2 hk j hj
      (Nat.zero_le _) n L v he
    exact ⟨hp,fun h' => ⟨(ht h').1,(congrArg paidLength (ht h').2).trans hK⟩⟩

theorem closed (hm : X.M = 0) (h : Ends C) : Ends (ledger C hm h) := by
  intro x
  filter_upwards [end_record C hm h x] with z hz
  obtain ⟨k,K,hK,hk⟩ := hz
  exact ⟨K,hK,k,hk⟩

end
end PaperMath.Bridge.Private
