module

public import PaperMath.Common.BridgeScriptMeasurable

/-! B.13–B.16. Virtual and forced traces agree on compatible tapes. Projected counts are actual counts and a different answer forces failure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter


namespace ScriptLaw

variable {ι β T A E : Type*} (P : Rules ι β T A E)

theorem virtual_iff (t : T) (e : E) (u v : ℕ → β) (j : ℕ) (π : History β)
    (x : ι → Bool) (z : A × Stream ι) (r : Note ι β)
    (hp : ∀ k, k < j → u k = v k) (hc : P.Compatible t e [] π) :
    chosen P u j π x z = some r ↔
      ∃ n, (shadow P (P.expertBit t e)).finiteTrace z.1 () () v j n z.2 x =
        some (.chosen r.value π r.reads) := by
  rw [chosen_iff]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,imitate (shadow P (reply π)) z.1 () () u v j n [] [] z.2 x _ _ _ _
      (by simp [completed]) hp (compatible_follows P t e π hc) hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,imitate (shadow P (P.expertBit t e)) z.1 () () v u j n [] [] z.2 x _ _ _ _
      (by simp [completed]) (fun k hk => (hp k hk).symm) (reply_follows π) hn⟩

theorem project (t : T) (u : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (s : List SignatureEvent) (π : History β) (hπ : P.decodePrefix u j [] s = some π)
    (x D : ι → Bool) (hD : P.EndsAt j D) (z : Sample A E ι)
    (hz : z ∈ P.successWithSignature t u last x s) :
    P.Compatible t z.1.2 [] π ∧ (z.1.1,z.2) ∈ alive P u j π x ∧
      (readout P u j π x z).2.value = u j ∧
      tally D (readout P u j π x z).2.reads = tally D (successReads (P.successTrace t u last x z)) := by
  obtain ⟨n,H,r,he,hs⟩ := hz
  obtain ⟨π',obs,hd,_,hc,ht,hc'⟩ :=
    P.project_signed_trace z.1.1 t z.1.2 u last j hj D hD n z.2 x H r he
  rw [hs,hπ] at hd
  cases Option.some.inj hd
  have hm : chosen P u j π x (z.1.1,z.2) = some ⟨u j,obs⟩ :=
    (chosen_iff _ _ _ _ _ _ _).mpr ⟨n,imitate P z.1.1 t z.1.2 u u j n [] [] z.2 x _ _ _ _
      (by simp [completed]) (fun _ _ => rfl) (reply_follows π) ht⟩
  refine ⟨hc,?_,?_,?_⟩
  · simp [alive,hm]
  · simp [readout,point,hm]
  · simp [readout,point,hm,P.successTrace_eq t u last x z n H r he,successReads,hc']

theorem excludes (t : T) (u v : ℕ → β) (last j : ℕ) (hj : j ≤ last)
    (π : History β) (y : ι → Bool) (hp : ∀ k, k < j → u k = v k) (hd : u j ≠ v j)
    (z : Sample A E ι) (hc : P.Compatible t z.1.2 [] π)
    (ha : (z.1.1,z.2) ∈ alive P u j π y) (hb : (readout P u j π y z).2.value = u j) :
    z ∉ P.eventualEvent t v last y (some (.chosen (v last))) := by
  intro h
  obtain ⟨n,H,r,hn,_⟩ := P.successTrace_witness t v j y z
    (P.success_subset_earlier t v last j hj y h)
  let R := shadow P (P.expertBit t z.1.2)
  have h₀ := no_abandonment P z.1.1 t z.1.2 v j n z.2 y _ _ _ hn
  have hh : chosen P u j π y (z.1.1,z.2) = some (readout P u j π y z).2 := by
    unfold readout point
    cases he : chosen P u j π y (z.1.1,z.2) with
    | none => exact (ha he).elim
    | some r => rfl
  obtain ⟨l,hl⟩ := (virtual_iff P t z.1.2 u v j π y _ _ hp hc).mp hh
  have h₁ := R.chosen_stable z.1.1 () () v j n (max n l) (le_max_left ..)
    [] [] z.2 y _ _ _ h₀
  have h₂ := R.chosen_stable z.1.1 () () v j l (max n l) (le_max_right ..)
    [] [] z.2 y _ _ _ hl
  exact hd (hb.symm.trans (PrefixTrace.chosen.inj (Option.some.inj (h₂.symm.trans h₁))).1)

end ScriptLaw

end
end PaperMath.Bridge
