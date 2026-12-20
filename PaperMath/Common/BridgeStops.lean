module

public import PaperMath.Common.BridgeRecords

/-! Complete sample paths in the original protocol. Even if absorption is early, the last submission reached witnesses every charge. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation
variable {ι β T A : Type*}

namespace Lesson

variable {D : Lesson ι β T A} {a : A} {t : T} {H : History β} {r : Reads ι}
  {q : Script ι β}

theorem ends_at (h : D.Ready a t H r q) (truth : ℕ → β) (x : ι → Bool) (w : Noise ι) :
    let out := q.run truth x (completed H) r w
    ∃ j, completed H ≤ j ∧ j ≤ D.target ∧ ∃ n b K,
      (D.rules.actualTrace a t () truth j n H r).evaluate x w = some (.chosen b K out.1) ∧
      paidWord K = D.send t ∧ (out.2 = true ↔ b = truth j) ∧ (b = truth j → j = D.target) := by
  induction q generalizing H r w with
  | last b =>
    have ht : completed H = D.target := h.valid
    refine ⟨completed H,le_rfl,ht.le,1,b,H,?_,h.word,?_,fun _ => ht⟩
    · rw [submission (b := b) h.action,ite_eq_left rfl]
      rfl
    · simp [Script.run,Script.track,QueryTree.evaluate]
  | step b q ih =>
    have ht : completed H < D.target := h.valid.1
    by_cases hb : b = truth (completed H)
    · obtain ⟨j,hj,hjt,n,c,K,he,hk,hg,hl⟩ := ih h.more w
      rw [completed_submitted] at hj
      refine ⟨j,by omega,hjt,n+1,c,K,?_,hk,?_,hl⟩
      · rw [submission (b := b) h.action,ite_eq_right (by omega : completed H ≠ j),ite_eq_left hb]
        simpa only [Script.run,Script.track,ite_eq_left hb,completed_submitted] using he
      · simpa only [Script.run,Script.track,ite_eq_left hb,completed_submitted] using hg
    · refine ⟨completed H,le_rfl,ht.le,1,b,H,?_,h.word,
        ?_,fun h' => (hb h').elim⟩
      · rw [submission (b := b) h.action,ite_eq_left rfl]
        simp [Script.run,Script.track,hb,QueryTree.evaluate]
      · simp [Script.run,Script.track,hb,QueryTree.evaluate]
  | ask i k ih =>
    obtain ⟨j,hj,hjt,n,b,K,he,hk,hg,hl⟩ :=
      ih _ (h.observe (Bool.xor (x i) (w 0 i))) (fun n => w (n+1))
    refine ⟨j,hj,hjt,n+1,b,K,?_,hk,hg,hl⟩
    rw [question h]
    exact he

variable (D : Lesson ι β T A)

def outcome (t : T) (truth : ℕ → β) (x : ι → Bool) (z : Sample A Unit ι) :=
  (D.plan z.1.1 (D.send t)).run truth x 0 [] z.2

theorem stops (t : T) (truth : ℕ → β) (x : ι → Bool) (z : Sample A Unit ι) :
    ∃ j, j ≤ D.target ∧ ∃ n b K, D.rules.finiteTrace z.1.1 t z.1.2 truth j n z.2 x =
        some (.chosen b K (D.outcome t truth x z).1) ∧ paidWord K = D.send t ∧
      ((D.outcome t truth x z).2 = true ↔ b = truth j) ∧ (b = truth j → j = D.target) := by
  have hz := ends_at (D.ready_wire z.1.1 t) truth x z.2
  rw [completed_wire] at hz
  obtain ⟨j,_,hjt,n,b,K,he,hk,hg,hl⟩ := hz
  refine ⟨j,hjt,D.width+n,b,K,?_,hk,hg,hl⟩
  rw [Rules.finiteTrace,show z.1.2 = () from rfl, D.delivered]
  exact he

theorem correct_iff (t : T) (truth : ℕ → β) (x : ι → Bool) (z : Sample A Unit ι) :
    z ∈ D.rules.eventualEvent t truth D.target x (some (.chosen (truth D.target))) ↔
      (D.outcome t truth x z).2 = true := by
  constructor
  · rintro ⟨n,hn⟩
    rw [← Rules.finiteTrace_erase] at hn
    cases he : D.rules.finiteTrace z.1.1 t z.1.2 truth D.target n z.2 x with
    | none => simp [he] at hn
    | some val =>
      cases val with
      | pending => simp [he,PrefixTrace.erase] at hn
      | chosen b H obs =>
        simp only [he,Option.map_some,PrefixTrace.erase,Option.some.injEq,PrefixAnswer.chosen.injEq] at hn
        exact ((D.records z.1.1 t le_rfl he).2.2 rfl).2.mpr hn
  · intro h
    obtain ⟨j,_,n,b,K,he,_,hg,hl⟩ := D.stops t truth x z
    have hb := hg.mp h
    have hj := hl hb
    subst j b
    refine ⟨n,?_⟩
    rw [← Rules.finiteTrace_erase,he]
    rfl

end Lesson

end
end PaperMath.Bridge
