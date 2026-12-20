module

public import PaperMath.Common.TranscriptProjection

/-! Projection at an arbitrary intermediate stage, including actual query
counts. A prefix may have an arbitrary successful continuation. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open scoped Classical
variable {ι β T A E : Type*}

/-- The total number of actual observations in a set of coordinates. -/
def tally (D : ι → Bool) (obs : List (ι × Bool)) : ℕ :=
  obs.countP (fun ib => D ib.1)

theorem tally_snoc (D : ι → Bool) (obs : List (ι × Bool)) (i : ι) (b : Bool) :
    tally D (obs ++ [(i,b)]) = tally D obs + (if D i then 1 else 0) := by
  simp [tally]

namespace Rules

/-- No coordinate in D remains accessible after the target stage. -/
def EndsAt (P : Rules ι β T A E) (j : ℕ) (D : ι → Bool) : Prop :=
  ∀ H i, j < completed H → P.allowed H i = true → D i = false

theorem tally_after_stage (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (last j : ℕ) (D : ι → Bool) (hD : P.EndsAt j D)
    (n : ℕ) (H : History β) (priv : List (ι × Bool)) (hH : j < completed H)
    (w : ℕ → ι → Bool) (x : ι → Bool) (v : β) (H' : History β) (obs : List (ι × Bool))
    (he : (P.actualTrace a t e truth last n H priv).evaluate x w = some (.chosen v H' obs)) :
    tally D obs = tally D priv := by
  induction n generalizing H priv w with
  | zero => simp [actualTrace, QueryTree.evaluate] at he
  | succ n ih =>
    rw [actualTrace] at he
    split at he
    · contradiction
    cases hd : P.agent a H priv with
    | query i =>
      simp only [hd] at he
      split at he
      · rename_i hallowed
        rw [QueryTree.evaluate] at he
        rw [ih H _ hH _ he, tally_snoc, hD H i hH hallowed]
        simp
      · contradiction
    | sendBit b =>
      simp only [hd] at he
      split at he
      · exact ih _ priv (by rw [completed_paid]; exact hH) w he
      · contradiction
    | takeExpertBit =>
      simp only [hd] at he
      split at he
      · exact ih _ priv (by rw [completed_paid]; exact hH) w he
      · contradiction
    | submit b =>
      simp only [hd] at he
      split at he
      · cases Option.some.inj he
        rfl
      · split at he
        · exact ih _ priv (by rw [completed_submitted]; omega) w he
        · contradiction
    | abandon | stall => simp [hd, QueryTree.evaluate] at he

/-- Every successful complete record determines an actual earlier submission
on the very same tapes and stream. The ordered markers and paid bits before
that submission are a prefix of the full signature. All D-counts are exact. -/
theorem trace_at_intermediate_stage (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (last j : ℕ) (hj : j ≤ last) (D : ι → Bool) (hD : P.EndsAt j D)
    (n : ℕ) (H : History β) (priv : List (ι × Bool)) (hH : completed H ≤ j)
    (w : ℕ → ι → Bool) (x : ι → Bool) (H' : History β) (obs : List (ι × Bool))
    (he : (P.actualTrace a t e truth last n H priv).evaluate x w =
      some (.chosen (truth last) H' obs)) :
    ∃ Hj obsj rest,
      (P.actualTrace a t e truth j n H priv).evaluate x w = some (.chosen (truth j) Hj obsj) ∧
      signature (H' ++ [.submitted (truth last)]) = signature Hj ++ .completion :: rest ∧
      tally D obs = tally D obsj := by
  induction n generalizing H priv w with
  | zero => simp [actualTrace, QueryTree.evaluate] at he
  | succ n ih =>
    rw [actualTrace] at he ⊢
    split at he
    · contradiction
    rename_i hab
    rw [ite_eq_right hab]
    cases hd : P.agent a H priv with
    | query i =>
      simp only [hd] at he
      dsimp only
      split at he
      · rename_i hall
        rw [ite_eq_left hall, QueryTree.evaluate]
        rw [QueryTree.evaluate] at he
        exact ih _ _ hH _ he
      · contradiction
    | sendBit b =>
      simp only [hd] at he
      dsimp only
      split at he
      · rename_i hp
        rw [ite_eq_left hp]
        exact ih _ _ (by rw [completed_paid]; exact hH) w he
      · contradiction
    | takeExpertBit =>
      simp only [hd] at he
      dsimp only
      split at he
      · rename_i hp
        rw [ite_eq_left hp]
        exact ih _ _ (by rw [completed_paid]; exact hH) w he
      · contradiction
    | submit b =>
      simp only [hd] at he
      dsimp only
      split at he
      · rename_i hlast
        have hje : j = last := by omega
        subst j
        rw [ite_eq_left hlast]
        exact ⟨H',obs,[],he,signature_submitted _ _,rfl⟩
      · rename_i hnlast
        split at he
        · rename_i hb
          by_cases hjc : completed H = j
          · rw [ite_eq_left hjc]
            have hsucc : completed (H ++ [PublicEvent.submitted b]) ≤ last := by
              rw [completed_submitted]; omega
            have hpost : j < completed (H ++ [PublicEvent.submitted b]) := by
              rw [completed_submitted]; omega
            have hrec := (P.actualTrace_allOutputs a t e truth last n _ priv hsucc).evaluate x w
              (.chosen (truth last) H' obs) he
            obtain ⟨tail,htail,_,_⟩ := hrec
            refine ⟨H,priv,signature (tail ++ [.submitted (truth last)]), ?_, ?_,
              P.tally_after_stage a t e truth last j D hD n _ _ hpost w x _ _ _ he⟩
            · simp [QueryTree.evaluate, hb, hjc]
            · rw [htail]
              simp [signature, List.map_append, List.append_assoc]
          · rw [ite_eq_right hjc, ite_eq_left hb]
            exact ih _ _ (by rw [completed_submitted]; omega) w he
        · contradiction
    | abandon | stall => simp [hd, QueryTree.evaluate] at he

/-- The fixed public script preceding j is insensitive to all later truths. -/
theorem decodePrefix_congr (P : Rules ι β T A E) (tx ty : ℕ → β) (j : ℕ)
    (h : ∀ k, k < j → tx k = ty k)
    (H : History β) (hH : completed H ≤ j) (s : List SignatureEvent) :
    P.decodePrefix tx j H s = P.decodePrefix ty j H s := by
  induction s generalizing H with
  | nil => rfl
  | cons event s ih =>
    cases event with
    | paid b =>
      rw [decodePrefix,decodePrefix]
      exact ih _ (by rw [completed_paid]; exact hH)
    | completion =>
      rw [decodePrefix,decodePrefix]
      by_cases he : completed H = j
      · rw [ite_eq_left he, ite_eq_left he]
      rw [ite_eq_right he, ite_eq_right he, h (completed H) (by omega)]
      exact ih _ (by rw [completed_submitted]; omega)

/-- Even with a fixed final signature, the number of observations and their
values are drawn from the original experiment. -/
theorem project_signed_trace (P : Rules ι β T A E) (a : A) (t : T) (e : E)
    (truth : ℕ → β) (last j : ℕ) (hj : j ≤ last) (D : ι → Bool) (hD : P.EndsAt j D)
    (n : ℕ) (w : ℕ → ι → Bool) (x : ι → Bool) (H : History β) (obs : List (ι × Bool))
    (he : P.finiteTrace a t e truth last n w x = some (.chosen (truth last) H obs)) :
    ∃ script obsj,
      P.decodePrefix truth j [] (signature (H ++ [.submitted (truth last)])) = some script ∧
      P.ValidScript truth j [] script ∧ P.Compatible t e [] script ∧
      P.finiteTrace a t e truth j n w x = some (.chosen (truth j) script obsj) ∧
      tally D obs = tally D obsj := by
  have h0 : completed ([] : History β) ≤ j := by simp [completed]
  obtain ⟨script,obsj,rest,he',hs,hd⟩ :=
    P.trace_at_intermediate_stage a t e truth last j hj D hD n [] [] h0 w x H obs he
  obtain ⟨suffix,hsuf,hv,hc⟩ := (P.actualTrace_allOutputs a t e truth j n [] [] h0).evaluate
    x w (.chosen (truth j) script obsj) he'
  simp only [List.nil_append] at hsuf
  subst script
  refine ⟨suffix,obsj,?_,hv,hc,he',hd⟩
  rw [hs]
  simpa using P.decodePrefix_validScript truth j [] suffix rest hv

theorem signed_success_compatible_at (P : Rules ι β T A E) (t : T)
    (truth : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (world : ι → Bool) (s : List SignatureEvent) (z : (A × E) × (ℕ → ι → Bool))
    (hz : z ∈ P.successWithSignature t truth last world s) :
    ∃ script, P.decodePrefix truth j [] s = some script ∧
      P.ValidScript truth j [] script ∧ P.Compatible t z.1.2 [] script := by
  obtain ⟨n,H,obs,he,hs⟩ := hz
  obtain ⟨script,_,hd,hv,hc,_⟩ := P.project_signed_trace z.1.1 t z.1.2 truth last j hj
    (fun _ => false) (fun _ _ _ _ => rfl) n z.2 world H obs he
  exact ⟨script,hs ▸ hd,hv,hc⟩

/-- Full success forces successful submission at each earlier stage. -/
theorem success_subset_earlier (P : Rules ι β T A E) (t : T)
    (truth : ℕ → β) (last j : ℕ) (hj : j ≤ last) (x : ι → Bool) :
    P.eventualEvent t truth last x (some (.chosen (truth last))) ⊆
      P.eventualEvent t truth j x (some (.chosen (truth j))) := by
  rintro z ⟨n,hn⟩
  rw [← P.finiteTrace_erase z.1.1 t z.1.2 truth last n z.2 x, Option.map_eq_some_iff] at hn
  obtain ⟨v,hv,he⟩ := hn
  cases v with
  | pending => contradiction
  | chosen b H obs =>
    cases he
    obtain ⟨script,obsj,_,_,_,h,_⟩ := P.project_signed_trace z.1.1 t z.1.2 truth last j hj
      (fun _ => false) (fun _ _ _ _ => rfl) n z.2 x H obs hv
    refine ⟨n,?_⟩
    rw [← P.finiteTrace_erase z.1.1 t z.1.2 truth j n z.2 x, h]
    rfl

end Rules
end
end PaperMath.Transcript.Protocol
