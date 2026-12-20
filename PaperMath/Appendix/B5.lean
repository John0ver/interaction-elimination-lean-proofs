module

public import PaperMath.Common.SignedMeans
public import PaperMath.Common.TranscriptActive

/-! B.35–B.37 (PDF pp. 29–30). A deterministic expert is represented
by a singleton tape. The agent may use an arbitrary probability space.
The compatibility condition additionally requires survival along the
prescribed public prefix, but makes no demand on later behavior. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Transcript.Protocol SignatureCounting
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

def replay (e : E) (j : Fin m) (a : ι → ZMod 2) (s : Word) (t : ρ → ZMod 2) : Prop :=
  ∃ H, X.P.decodePrefix (X.answer a) j.val [] s = some H ∧
    X.P.Compatible t e [] H ∧ X.P.activeOn t e [] H

def deterministicCell (e : E) (j : Fin m) (a : ι → ZMod 2) (s : Word) :=
  recordCell X.M X.stage j a (X.replay e j a s)

theorem deterministic_saturated (e : E) (j : Fin m) (a : ι → ZMod 2) (s : Word) :
    Saturated (X.deterministicCell e j a s)
      (orthogonal (stageKnowledge (rowSpace X.M) X.stage j.val)) :=
  recordCell_saturated X.M X.stage j a _

variable [Subsingleton E]

theorem deterministic_root (e : E) (j : Fin m) (a x : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i) (hq : 0 < X.q x s) :
    currentRestriction X.stage j.val x ∈ X.deterministicCell e j a s := by
  have hn : (X.signed x (m-1) s).Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    simp [q,he] at hq
  obtain ⟨z,n,H,obs,he,hs⟩ := hn
  obtain ⟨script,reads,hd,_,hc,ht,_⟩ := X.P.project_signed_trace _ _ _ _ (m-1) j.val (by omega)
    (fun _ => false) (fun _ _ _ _ => rfl) n _ _ H obs he
  have hh := X.P.active_at_submission _ _ _ _ _ _ _ _ script reads ht
  rw [hs] at hd
  refine ⟨x,ha,rfl,script,?_,?_⟩
  · rw [X.P.decodePrefix_congr (X.answer a) (X.answer x) j.val
      (earlier_answers X.stage X.u a x j.val ha) [] (by simp [completed]) s]
    exact hd
  · rw [Subsingleton.elim e z.1.2]
    exact ⟨hc,hh⟩

theorem replay_certain (e : E) (j : Fin m) (a : ι → ZMod 2) (s : Word) (t : ρ → ZMod 2)
    (hr : X.replay e j a s t) : X.compatibility j a s t = 1 := by
  obtain ⟨H,hd,hc,_⟩ := hr
  have hu : {e' | X.P.Compatible t e' [] H} = Set.univ :=
    Set.eq_univ_of_forall fun e' => by rw [Subsingleton.elim e' e]; exact hc
  simp [compatibility, Rules.alpha,hd,hu]

theorem deterministic_subset (e : E) (j : Fin m) (a : ι → ZMod 2) (s : Word) :
    X.deterministicCell e j a s ⊆ X.thresholdCell 1 j a s := by
  rintro b ⟨y,hprev,hb,hy⟩
  exact ⟨y,hprev,hb,(X.replay_certain e j a s _ hy).ge⟩

/-- The error term on the right of B.37 is the world-wise failure
probability. A deterministic compatible witness has probability one. -/
theorem appendix_B37 {ε : ℝ} (hrisk : X.Reliable ε)
    (e : E) (j : Fin m) (x y : ι → ZMod 2) (s : Word)
    (hprev : ∀ i, (X.stage i).val < j.val → x i = y i)
    (hdiff : ∃ i, (X.stage i).val = j.val ∧ x i ≠ y i)
    (hy : X.replay e j x s (X.M.mulVec y)) :
    (∫ z in X.signed x (m-1) s,
      (1/7:ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => (X.stage i).val = j.val ∧ x i ≠ y i),
        X.calls x (m-1) z i) ∂X.μ) ≤ ε := by
  have h := (X.P.appendix_B2_matrix X.privateA X.privateE X.nonnegative X.le_one
    X.measurable X.M X.stage X.localQueries X.u j s x X.low X.high hrisk).2.2.2 y hprev hdiff
  have he := X.replay_certain e j x s _ hy
  unfold compatibility answer at he
  rw [he,one_mul] at h
  exact h

theorem appendix_B5 {ε : ℝ} (hrisk : X.Reliable ε)
    (e : E) (j : Fin m) (a x : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i)
    (hq : 0 < X.q x s) (hf : X.FiniteCalls x (m-1)) :
    AdmissibleCell (stageKnowledge (rowSpace X.M) X.stage j.val) (X.deterministicCell e j a s) ∧
    ∀ b ∈ X.deterministicCell e j a s, b ≠ currentRestriction X.stage j.val x →
      X.q x s * Real.exp (-(Real.log 7) *
        ∑ i ∈ differingCoordinates (currentRestriction X.stage j.val x) b,
          X.signedMean x s i.val) ≤ ε := by
  refine ⟨⟨⟨_,X.deterministic_root e j a x s ha hq⟩,X.deterministic_saturated e j a s⟩,?_⟩
  intro b hb hne
  simpa only [one_mul] using X.appendix_B23 hrisk zero_le_one j a x s ha hq hf b
    (X.deterministic_subset e j a s hb) hne

end
end PaperMath.Observation.Experiment
