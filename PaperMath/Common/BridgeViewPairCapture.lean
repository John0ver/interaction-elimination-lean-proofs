module

public import PaperMath.Common.BridgeViewPairLevel

/-! B.51. Increasing stage observations and the charge at the first correct unpaid submission. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

variable (x : Word ι)

abbrev level (k : ℕ) := response X z j x k (countF X z j x)

theorem level_nonneg (k : ℕ) (b : Word ι × Stream ι) : 0 ≤ level X z j x k b :=
  used_nonneg _ _ _ _

theorem level_mono (b : Word ι × Stream ι) : Monotone fun k => level X z j x k b := by
  intro k l hkl
  have h0 := level_nonneg X z j x l b
  simp only [level,response,value,countF]
  cases h : (X.P.actualTrace z.1.1 (X.M.mulVec b.1) z.1.2 (X.answer b.1) j.val k
      (old X z j x) (privateReads X z j x)).evaluate (observedBits b.1) b.2 with
  | none => exact h0
  | some r =>
    cases r with
    | pending => exact h0
    | chosen u H r =>
      have hl := X.P.chosen_stable _ _ _ _ _ _ _ hkl _ _ _ _ _ _ _ h
      rw [hl]

/-- Every new observation on a free-success trace belongs to this block.
Earlier observations in the private list can only increase the full tally. -/
theorem charge_captured :
    ∀ᵐ b ∂oneRun X z j x, b ∈ good X z j x →
      ∃ k, (charge X z j x b:ℝ) ≤ level X z j x k b := by
  have hp : MeasurePreserving Prod.fst (oneRun X z j x) (posterior X z j x) :=
    measurePreserving_fst
  filter_upwards [identification X z j x,
    hp.quasiMeasurePreserving.ae (supported (tag X z j) x)] with b h ht
  intro hg
  obtain ⟨r,hr⟩ := h.1.mp hg
  have hc := (h.2 r hr).1
  have hs := ((actual_submission X z j x b ht _ r).mpr hr).2
  let S := (single X z j x).S
  obtain ⟨n,hn⟩ := (S.read_iff (fun _ : Unit => false)
    (observedBits x) ((),b.2) _ _).mp hs
  have hv : ∀ c ∈ r, X.P.allowed (old X z j x) c.1 = true :=
    valid_reads S (fun _ : Unit => false) () (observedBits x) _ r n [] b.2 (by simp) hn
  have he : tally (X.blockMask j) r = r.length := by
    have hmask (c) (hmem : c ∈ r) : X.blockMask j c.1 = true := by
      exact decide_eq_true ((X.localQueries _ _ (hv c hmem)).trans (state_completed X z j x))
    rw [identical_count (X.blockMask j) (fun _ => true) hmask]
    simp [tally]
  obtain ⟨k,hk⟩ := hr
  refine ⟨k,?_⟩
  simp only [level,response,value,countF,hk,used,hc]
  have hr' : r.length ≤ tally (X.blockMask j) (privateReads X z j x ++ r) := by
    rw [← he]
    unfold tally
    rw [List.countP_append]
    exact Nat.le_add_left _ _
  exact_mod_cast hr'

end PairLaw
end ViewTest

end
end PaperMath.Bridge
