module

public import PaperMath.Common.ParityAdaptive
public import PaperMath.Common.TranscriptProtocol

/-! The same parser, private decisions, and expert rule are used in
both interfaces. Count all paid actions before a truncation, including
those on abandoned or unsuccessful paths. -/
@[expose] public section
namespace PaperMath.LocalParity
noncomputable section
open Transcript Transcript.Protocol
open scoped Classical
variable {ι β T A E : Type*} {s : ℕ}

def paid (P : Rules (Tool ι s) β T A E) (a : A) (t : T) (e : E) (truth : ℕ → β)
    (target : ℕ) : ∀ (n : ℕ) (H : History β) (v : List (Tool ι s × Bool)),
      (P.actual a t e truth target n H v).Record → ℕ
  | 0,_,_ => fun _ => 0
  | n+1,H,v => by
    rw [Rules.actual]
    split
    · exact fun _ => 0
    split
    · rename_i i _
      split
      · exact fun r => paid P a t e truth target n H (v ++ [(i,r.1)]) r.2
      · exact fun _ => 0
    · rename_i b _
      split
      · exact fun r => 1 + paid P a t e truth target n (H ++ [.paid .agent b]) v r
      · exact fun _ => 0
    · split
      · exact fun r => 1 + paid P a t e truth target n
          (H ++ [.paid .expert (P.expertBit t e H)]) v r
      · exact fun _ => 0
    · rename_i b _
      split
      · exact fun _ => 0
      split
      · exact paid P a t e truth target n (H ++ [.submitted b]) v
      · exact fun _ => 0
    · exact fun _ => 0
    · exact fun _ => 0

def Local {m : ℕ} (P : Rules (Tool ι s) β T A E) (stage : ι → Fin m) : Prop :=
  ∀ H i, P.allowed H i = true → i.allowed stage (completed H)

theorem current_input {m : ℕ} (P : Rules (Tool ι s) β T A E) (stage : ι → Fin m)
    (hl : Local P stage) (H : History β) (i : Tool ι s) (hi : P.allowed H i = true)
    (k : i.support) : (stage k.val).val = completed H := i.local_only (hl H i hi) k

end
end PaperMath.LocalParity
