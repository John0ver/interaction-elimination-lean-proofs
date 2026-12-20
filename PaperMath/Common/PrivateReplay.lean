module

public import PaperMath.Common.BridgeClasses
public import PaperMath.Common.ZeroRecordSimulation

/-! H.2. Reconstruct a private virtual history by replay. Divergence before any outward move can be assigned abandonment. A finite move is unique at every larger truncation. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

/-- A visible move is a query, a submission or abandonment. -/
abbrev Move (ι β : Type*) := Option (ι ⊕ β)

def outward : Move ι β → AgentAction ι β
  | some (.inl i) => .query i
  | some (.inr b) => .submit b
  | none => .abandon

variable (D : Agent ι β Z) (z : Z)

/-- Truncate the private replay after n virtual actions. The only input
from the real interaction is the number of submitted blocks and the
sequence of previous observations. -/
def scan (j : ℕ) : ℕ → History β → Reads ι → Reads ι → Option (Move ι β)
  | 0,_,_,_ => none
  | n+1,H,o,t =>
    match D z H o with
    | .remember a b => scan j n (H ++ [.paid a b]) o t
    | .ask i => match t with
      | [] => some (some (.inl i))
      | v::vs => scan j n H (o ++ [v]) vs
    | .submit b => if completed H < j then scan j n (H ++ [.submitted b]) o t
      else some (some (.inr b))
    | .stall | .abandon => some none

theorem stable (j n k : ℕ) (H : History β) (o t : Reads ι) (c : Move ι β)
    (he : scan D z j n H o t = some c) (hle : n ≤ k) :
    scan D z j k H o t = some c := by
  induction n generalizing k H o t with
  | zero => simp [scan] at he
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [scan] at he ⊢
      have hk := Nat.le_of_succ_le_succ hle
      cases hD : D z H o <;> simp only [hD] at he <;> simp only
      · cases t with
        | nil => exact he
        | cons v t => exact ih k _ _ _ he hk
      · exact ih k _ _ _ he hk
      · split at he
        · rename_i h
          rw [ite_eq_left h]
          exact ih k _ _ _ he hk
        · rename_i h
          rwa [ite_eq_right h]
      · exact he
      · exact he

def found (j : ℕ) (r : Reads ι) (c : Move ι β) : Prop :=
  ∃ n, scan D z j n [] [] r = some c

def choice (j : ℕ) (r : Reads ι) : Move ι β :=
  if h : ∃ c, found D z j r c then h.choose else none

theorem choice_eq {j : ℕ} {r : Reads ι} {c : Move ι β}
    (he : found D z j r c) : choice D z j r = c := by
  have h : ∃ c, found D z j r c := ⟨c,he⟩
  rw [choice,dite_eq_left h]
  obtain ⟨n,hn⟩ := h.choose_spec
  obtain ⟨k,hk⟩ := he
  exact Option.some.inj ((stable D z j n (max n k) _ _ _ _ hn (le_max_left _ _)).symm.trans
    (stable D z j k _ _ _ _ _ hk (le_max_right _ _)))

def Link (H : History β) (o : Reads ι) : Prop :=
  ∀ j, completed H ≤ j → ∀ t n c, scan D z j n H o t = some c →
    found D z j (o ++ t) c

theorem start : Link D z [] [] := by
  intro j _ t n c he
  exact ⟨n,he⟩

variable {D z} {H : History β} {o : Reads ι}

theorem Link.local_move (hl : Link D z H o) (c : Move ι β)
    (he : scan D z (completed H) 1 H o [] = some c) :
    choice D z (completed H) o = c := by
  apply choice_eq
  simpa only [List.append_nil] using hl _ le_rfl [] 1 c he

theorem Link.bit (hl : Link D z H o) {a : Speaker} {b : Bool}
    (he : D z H o = .remember a b) : Link D z (H ++ [.paid a b]) o := by
  intro j hj t n c hn
  rw [completed_paid] at hj
  apply hl j hj t (n+1)
  rw [scan,he]
  exact hn

theorem Link.read (hl : Link D z H o) {i : ι} (he : D z H o = .ask i) (b : Bool) :
    Link D z H (o ++ [(i,b)]) := by
  intro j hj t n c hn
  rw [List.append_assoc]
  apply hl j hj ((i,b)::t) (n+1)
  rw [scan,he]
  exact hn

theorem Link.block (hl : Link D z H o) {b : β} (he : D z H o = .submit b) :
    Link D z (H ++ [.submitted b]) o := by
  intro j hj t n c hn
  rw [completed_submitted] at hj
  apply hl j (by omega) t (n+1)
  simp only [scan,he,show completed H < j from hj,ite_true]
  exact hn

end
end PaperMath.Bridge.Private
