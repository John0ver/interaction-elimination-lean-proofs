module

public import PaperMath.Common.StageGroups

/-! Public history calculus for B.6. The raw word drops all submissions.
The set of stages with a paid bit has cardinality at most its length. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open scoped Classical
variable {β : Type*}

def paidWord (H : History β) : List Bool :=
  H.filterMap fun b => match b with | .paid _ bit => some bit | .submitted _ => none

theorem paid_append (L R : History β) : paidWord (L ++ R) = paidWord L ++ paidWord R := by
  simp [paidWord]

theorem paid_prefix {L H : History β} (h : L <+: H) : paidWord L <+: paidWord H := by
  obtain ⟨R,rfl⟩ := h
  exact ⟨_,(paid_append _ _).symm⟩

theorem paid_length (H : History β) : (paidWord H).length = Observation.paidLength H := by
  induction H with
  | nil => rfl
  | cons b L ih => cases b <;> simp_all [paidWord,Observation.paidLength]

theorem same_next_bit {L T : List Bool} {b c : Bool}
    (hb : L ++ [b] <+: T) (hc : L ++ [c] <+: T) : b = c := by
  obtain ⟨R,hR⟩ := hb
  obtain ⟨S,hS⟩ := hc
  have h := hR.trans hS.symm
  rw [List.append_assoc,List.append_assoc] at h
  exact (List.cons.inj (List.append_cancel_left h)).1

def paidStages : ℕ → History β → Finset ℕ
  | _, [] => ∅
  | j, .paid _ _ :: L => insert j (paidStages j L)
  | j, .submitted _ :: L => paidStages (j+1) L

theorem paidStages_card (r : ℕ) (H : History β) :
    (paidStages r H).card ≤ Observation.paidLength H := by
  induction H generalizing r with
  | nil => simp [paidStages]
  | cons b L ih =>
    cases b with
    | paid who bit =>
      rw [paidStages]
      apply (Finset.card_insert_le _ _).trans
      simpa [Observation.paidLength] using Nat.add_le_add_right (ih r) 1
    | submitted a => simpa [paidStages,Observation.paidLength] using ih (r+1)

theorem paidStages_append (r : ℕ) (L R : History β) :
    paidStages r (L ++ R) = paidStages r L ∪ paidStages (r + completed L) R := by
  induction L generalizing r with
  | nil => simp [paidStages,completed]
  | cons b L ih =>
    cases b with
    | paid who bit => simp [paidStages,ih,completed,Finset.insert_union]
    | submitted a =>
      simp only [List.cons_append,paidStages,ih]
      rw [show r + completed (.submitted a :: L) = (r+1) + completed L by
        simp [completed]; omega]

theorem paidStages_subset {L H : History β} (h : L <+: H) : paidStages 0 L ⊆ paidStages 0 H := by
  obtain ⟨R,rfl⟩ := h
  rw [paidStages_append]
  exact Finset.subset_union_left

theorem opening_of_free (H : History β) (j : ℕ) (hj : completed H = j)
    (hfree : j ∉ paidStages 0 H) : Observation.Experiment.opening j H := by
  refine ⟨hj,?_⟩
  rintro L ⟨R,rfl⟩ h
  cases R with
  | nil => simp
  | cons b R =>
    cases b with
    | paid who bit =>
      exfalso
      apply hfree
      rw [paidStages_append,h,zero_add,paidStages]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    | submitted a =>
      simp [completed] at hj h
      omega

namespace Rules
variable {ι T A E : Type*} (P : Rules ι β T A E)

theorem decode_prefix_history (u : ℕ → β) (last j : ℕ) (H L K : History β)
    (hv : P.ValidScript u last H L)
    (hd : P.decodePrefix u j H (signature L ++ [.completion]) = some K) :
    K <+: H ++ L := by
  induction L generalizing H with
  | nil =>
    simp only [signature,List.map_nil,List.nil_append,decodePrefix] at hd
    split at hd
    · cases Option.some.inj hd
      simp
    · contradiction
  | cons b L ih =>
    have happ : H ++ b :: L = (H ++ [b]) ++ L := (List.append_assoc H [b] L).symm
    cases b with
    | paid who bit =>
      simp only [signature,List.map_cons,List.cons_append,decodePrefix] at hd
      rw [hv.1] at hd
      rw [happ]
      exact ih _ hv.2 hd
    | submitted a =>
      simp only [signature,List.map_cons,List.cons_append,decodePrefix] at hd
      split at hd
      · cases Option.some.inj hd
        exact ⟨_,rfl⟩
      · rw [← hv.2.1] at hd
        rw [happ]
        exact ih _ hv.2.2 hd

theorem chosen_history_prefix (a : A) (t : T) (e : E) (u : ℕ → β) (last j k : ℕ)
    (w : ℕ → ι → Bool) (x : ι → Bool) (H : History β) (o : List (ι × Bool))
    (he : P.finiteTrace a t e u last k w x = some (.chosen (u last) H o)) (K : History β)
    (hd : P.decodePrefix u j [] (signature (H ++ [.submitted (u last)])) = some K) :
    K <+: H := by
  obtain ⟨S,hS,hv,_⟩ := (P.actualTrace_allOutputs a t e u last k [] [] (by simp [completed])).evaluate
    x w (.chosen (u last) H o) he
  rw [signature_submitted,hS,List.nil_append] at hd
  rw [hS]
  exact P.decode_prefix_history u last j [] S K hv hd

end Rules
end
end PaperMath.Transcript.Protocol
