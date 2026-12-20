module

public import PaperMath.Common.BridgeScript

/-! The public word has finished. Replaying the original plan at any extension equals the remaining plan, even when consecutive queries have the same index. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation
variable {ι β T A : Type*}

namespace Lesson

variable {D : Lesson ι β T A} {a : A} {t : T} {H : History β} {r : Reads ι}
  {q : Script ι β}

structure Ready (D : Lesson ι β T A) (a : A) (t : T) (H : History β) (r : Reads ι)
    (q : Script ι β) : Prop where
  word : paidWord H = D.send t
  valid : q.Valid D.stage D.target (completed H)
  rest : ∀ (d : ℕ) (v : Reads ι),
    (D.plan a (D.send t)).scan (completed H + d) (r ++ v) = q.scan d v

theorem Ready.action (h : D.Ready a t H r q) :
    D.rules.agent a H r = q.scan 0 [] := by
  simpa [rules,h.word,D.size] using h.rest 0 []

theorem Ready.more {b : β} (h : D.Ready a t H r (.step b q)) :
    D.Ready a t (H ++ [.submitted b]) r q := by
  refine ⟨by rw [paidWord_step,h.word],by rw [completed_submitted]; exact h.valid.2,?_⟩
  intro d v
  rw [completed_submitted,show completed H + 1 + d = completed H + (d + 1) by omega,
    h.rest,Script.scan]

theorem Ready.observe {i : ι} {k : Bool → Script ι β} (h : D.Ready a t H r (.ask i k))
    (b : Bool) : D.Ready a t H (r ++ [(i,b)]) (k b) := by
  refine ⟨h.word,h.valid.2 b,?_⟩
  intro d v
  rw [List.append_assoc,h.rest]
  rfl

def wire (β : Type*) (s : List Bool) : History β := s.map (.paid .expert ·)

theorem paid_wire (s : List Bool) : paidWord (wire β s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [paidWord,wire] at ih ⊢

theorem completed_wire (s : List Bool) : completed (wire β s) = 0 := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [completed,wire]

theorem ready_wire (D : Lesson ι β T A) (a : A) (t : T) :
    D.Ready a t (wire β (D.send t)) [] (D.plan a (D.send t)) :=
  ⟨paid_wire _,by rw [completed_wire]; exact D.valid a t,
    fun _ _ => by rw [completed_wire,Nat.zero_add,List.nil_append]⟩

theorem receive (D : Lesson ι β T A) (a : A) (t : T) (truth : ℕ → β) (j n : ℕ)
    (s f : List Bool) (hw : D.send t = s ++ f) :
    D.rules.actualTrace a t () truth j (f.length + n) (wire β s) [] =
      D.rules.actualTrace a t () truth j n (wire β (D.send t)) [] := by
  induction f generalizing s with
  | nil => simp [hw]
  | cons b f ih =>
    have hl : s.length < D.width := by rw [← D.size t,hw,List.length_append,List.length_cons]; omega
    have hb : (D.send t)[s.length]?.getD false = b := by simp [hw]
    have ha : D.rules.agent a (wire β s) [] = .takeExpertBit := by simp [rules,paid_wire,hl]
    have he : D.rules.expertBit t () (wire β s) = b := by simp [rules,paid_wire,hb]
    rw [List.length_cons,Nat.succ_add,Rules.actualTrace,ha]
    rw [show D.rules.expertAbandons t () (wire β s) = false from rfl, ite_eq_right (by decide : ¬ false = true)]
    simp only [show D.rules.parser (wire β s) = .expert from rfl,he,ite_true]
    simpa only [wire,List.map_append,List.map_cons,List.map_nil] using ih (s ++ [b]) (by simp [hw])

theorem delivered (D : Lesson ι β T A) (a : A) (t : T) (truth : ℕ → β) (j n : ℕ) :
    D.rules.actualTrace a t () truth j (D.width + n) [] [] =
      D.rules.actualTrace a t () truth j n (wire β (D.send t)) [] := by
  simpa only [D.size,show wire β [] = [] from rfl] using
    D.receive a t truth j n [] (D.send t) rfl

end Lesson

end
end PaperMath.Bridge
