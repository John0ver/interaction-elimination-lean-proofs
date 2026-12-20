module

public import PaperMath.Common.BridgeViewPairChain

/-! B.49 and B.50. Every counted response concerns the current block. The infinite-mean conclusion uses the extended integral. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ScriptLaw


namespace ViewTest
namespace PairLaw

section Allowed
variable {ι β Ω : Type*} (S : Opening ι β) (d : Ω → Bool) (u : Ω)
  (x : ι → Bool) (v : Option β) (r : Reads ι)

theorem valid_reads (n : ℕ) (l : Reads ι) (w : Stream ι)
    (hl : ∀ c ∈ l, S.allowed c.1 = true)
    (h : ((S.gate d).actualTrace u () () (fun _ => none) 0 n [] l).evaluate x w =
      some (.chosen v [] r)) : ∀ c ∈ r, S.allowed c.1 = true := by
  induction n generalizing l w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at h
  | succ n ih =>
    rw [Rules.actualTrace] at h
    by_cases hd : d u = true
    · simp [hd,completed,QueryTree.evaluate] at h
      obtain ⟨_,hr⟩ := h
      exact hr ▸ hl
    simp only [hd,Bool.false_eq_true,↓reduceIte] at h
    cases he : S.next l with
    | query i =>
      simp only [he,Before.cut] at h
      by_cases hi : S.allowed i = true
      · simp only [hi,↓reduceIte,QueryTree.evaluate] at h
        apply ih _ _ _ h
        intro c hc
        rcases List.mem_append.mp hc with ha|hb
        · exact hl _ ha
        · rw [List.mem_singleton.mp hb]
          exact hi
      · simp [hi,QueryTree.evaluate] at h
    | submit _ | abandon | sendBit _ | takeExpertBit =>
      simp [he,Before.cut,completed,QueryTree.evaluate] at h
      obtain ⟨_,hr⟩ := h
      exact hr ▸ hl
    | stall => simp [he,Before.cut,QueryTree.evaluate] at h

theorem record_valid (z : Ω × Stream ι) :
    ∀ c ∈ (point (S.gate d) (fun _ => none) 0 [] x z).2.reads, S.allowed c.1 = true := by
  change ∀ c ∈ ((S.read d x z).getD ⟨none,[]⟩).reads, S.allowed c.1 = true
  cases h : S.read d x z with
  | none => simp
  | some b =>
    obtain ⟨n,hn⟩ := (S.read_iff d x z b.value b.reads).mp h
    exact valid_reads S d z.1 x b.value b.reads n [] z.2 (by simp) hn

end Allowed

open Observation Observation.Experiment ViewTest.Opening

variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m) (z : Sample A E ι) (j : Fin m)

variable (x y : Word ι)

omit [Fintype ι] in
theorem identical_count {r : Reads ι} (f g : ι → Bool)
    (h : ∀ c ∈ r, f c.1 = g c.1) : tally f r = tally g r := by
  unfold tally
  induction r with
  | nil => rfl
  | cons b r ih =>
    have hb := h b (by simp)
    have hl := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.countP_cons,hb,hl]

/-- The exponent counts precisely the observations at which the two
drawn roots differ. Later coordinates cannot change this exponent. -/
theorem count_exact (hk : key X z j x = key X z j y) :
    ∀ᵐ w ∂pairedRun X z j x y,
      let r := (model X z j x).record (observedBits x) w
      (∀ c ∈ r.2.reads, (X.stage c.1).val = j.val) ∧
      D X z j x y w = tally (Pair.diff (observedBits w.1.1) (observedBits w.1.2)) r.2.reads := by
  filter_upwards [common_view X z j x y hk] with w hw
  intro r
  have h : ∀ c ∈ r.2.reads, X.P.allowed (old X z j x) c.1 = true :=
    record_valid (model X z j x).S (model X z j x).abort (observedBits x) w
  constructor
  · exact fun c hc => (X.localQueries _ _ (h c hc)).trans (state_completed X z j x)
  · apply identical_count
    intro c hc
    have ha := (local_word X z j x hw.1).2 _ (h c hc)
    have hb := (local_word X z j x hw.2.1).2 _ (h c hc)
    simp [Pair.diff,ha,hb]

open scoped ENNReal

theorem infinite_at_zero (hk : key X z j x = key X z j y)
    (hd : restrictRoot X.stage j x ≠ restrictRoot X.stage j y)
    (hq : 0 < qA X z j x) (he : err X z j y = 0) :
    (∫⁻ w in good X z j x, (charge X z j x w : ℝ≥0∞) ∂oneRun X z j x) = ∞ := by
  by_contra h
  have hm : Measurable (fun w => (charge X z j x w:ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((single X z j x).mc (observedBits x))
  apply zero_error X z j x y hk hd hq he
  refine ⟨hm.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun w => Nat.cast_nonneg (α := ℝ) (charge X z j x w)))).mpr
  simpa using (lt_top_iff_ne_top.mpr h)

end PairLaw
end ViewTest

end
end PaperMath.Bridge
