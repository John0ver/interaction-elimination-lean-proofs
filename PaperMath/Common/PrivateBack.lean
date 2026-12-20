module

public import PaperMath.Common.PrivateMoves

/-! H.2, converse simulation. Establish that every visible query or submission of the private replay was reached in the original transducer. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

variable {D : Agent ι β Z} {z : Z} {H : History β} {o : Reads ι}

def Back (D : Agent ι β Z) (z : Z) (H : History β) (o : Reads ι) : Prop :=
  ∀ j, completed H ≤ j → ∀ t c, found D z j (o ++ t) c →
    ∃ n, scan D z j n H o t = some c

theorem root (D : Agent ι β Z) (z : Z) : Back D z [] [] := by
  intro j _ t c he
  exact he

theorem Back.bit (hl : Back D z H o) {a : Speaker} {b : Bool}
    (he : D z H o = .remember a b) : Back D z (H ++ [.paid a b]) o := by
  intro j hj t c hn
  rw [completed_paid] at hj
  obtain ⟨n,h⟩ := hl j hj t c hn
  cases n with
  | zero => contradiction
  | succ n => exact ⟨n,by simpa only [scan,he] using h⟩

theorem Back.read (hl : Back D z H o) {i : ι} (he : D z H o = .ask i) (b : Bool) :
    Back D z H (o ++ [(i,b)]) := by
  intro j hj t c hn
  rw [List.append_assoc] at hn
  obtain ⟨n,h⟩ := hl j hj ((i,b)::t) c hn
  cases n with
  | zero => contradiction
  | succ n => exact ⟨n,by simpa only [scan,he] using h⟩

theorem Back.block (hl : Back D z H o) {b : β} (he : D z H o = .submit b) :
    Back D z (H ++ [.submitted b]) o := by
  intro j hj t c hn
  rw [completed_submitted] at hj
  obtain ⟨n,h⟩ := hl j (by omega) t c hn
  cases n with
  | zero => contradiction
  | succ n => exact ⟨n,by simpa only [scan,he,show completed H < j from hj,ite_true] using h⟩

theorem Back.next (hl : Back D z H o) {v : ι ⊕ β}
    (hv : choice D z (completed H) o = some v) :
    ∃ n, scan D z (completed H) n H o [] = some (some v) := by
  apply hl _ le_rfl
  rw [List.append_nil]
  unfold choice at hv
  split at hv
  · rename_i h
    exact hv ▸ h.choose_spec
  · contradiction

def visible : ι ⊕ β → Step ι β
  | .inl i => .ask i
  | .inr b => .submit b

/-- Eliminate the intervening private memory steps. Any subsequent
successful trace can be prefixed by exactly those steps. -/
theorem reveal (hl : Back D z H o) (x : ι → Bool) (u : ℕ → β) (j : ℕ)
    (w : Noise ι) (b : β) (r : Reads ι) {v : ι ⊕ β} {n : ℕ}
    (hn : scan D z (completed H) n H o [] = some (some v)) :
    ∃ K, completed K = completed H ∧ Back D z K o ∧ D z K o = visible v ∧
      ∀ l L, (Solo.run D z u j l K o).evaluate x w = some (.chosen b L r) →
        ∃ k, (Solo.run D z u j k H o).evaluate x w = some (.chosen b L r) := by
  induction n generalizing H with
  | zero => contradiction
  | succ n ih =>
    cases he : D z H o with
    | remember a t =>
      have h : scan D z (completed (H ++ [.paid a t])) n (H ++ [.paid a t]) o [] =
          some (some v) := by
        rw [completed_paid]
        simpa only [scan,he] using hn
      obtain ⟨K,hK,hb,hm,hs⟩ := ih (hl.bit he) h
      refine ⟨K,hK.trans (completed_paid _ _ _),hb,hm,?_⟩
      intro l L ht
      obtain ⟨k,hk⟩ := hs l L ht
      exact ⟨k+1,by simpa only [Solo.run,he] using hk⟩
    | stall | abandon => simp [scan,he] at hn
    | ask i =>
      simp [scan,he] at hn
      subst v
      exact ⟨H,rfl,hl,he,fun l _ h => ⟨l,h⟩⟩
    | submit y =>
      simp [scan,he] at hn
      subst v
      exact ⟨H,rfl,hl,he,fun l _ h => ⟨l,h⟩⟩

end
end PaperMath.Bridge.Private
