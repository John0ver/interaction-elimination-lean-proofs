module

public import PaperMath.Common.PrivateMoves

/-! All termination events pass through private replay, including both kinds of abandonment and the first wrong submission. The resulting public history has no additional charged symbols. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

open PaperMath.Bridge.Path
variable (x : ι → Bool) (P : Rules ι β T A E) (t : T) (z : A × E) (slot : ι → ℕ)
  (u : ℕ → β) {H V : History β} {o : Reads ι}

theorem terminates (hp : P.LocalQueries slot) (last n : ℕ) (H V : History β)
    (o : Reads ι) (w : Noise ι) (hc : completed V = completed H)
    (hl : Link (localRule P t) z H o) {K : History β} {r : Reads ι}
    (he : stop x P z.1 t z.2 u last n H o w = some (K,r)) :
    ∃ k L, stop x (rules P t slot) z t () u last k V o w = some (L,r) ∧
      paidLength L = paidLength V := by
  induction n generalizing H V o w with
  | zero => simp [stop] at he
  | succ n ih =>
    rw [stop] at he
    split at he
    · rename_i h
      have ha : localRule P t z H o = .abandon := by simp [localRule,h]
      have hm := abandon P t z slot hc hl ha
      cases he
      exact ⟨1,V,by simp [stop,not_abandoned,hm],rfl⟩
    rename_i h
    cases ha : P.agent z.1 H o with
    | stall => simp [ha] at he
    | abandon =>
      have hd : localRule P t z H o = .abandon := by simp [localRule,h,ha]
      have hm := Private.abandon P t z slot hc hl hd
      simp only [ha] at he
      cases he
      exact ⟨1,V,by simp [stop,not_abandoned,hm],rfl⟩
    | sendBit b =>
      simp only [ha] at he
      split at he
      · rename_i hh
        have hd : localRule P t z H o = .remember .agent b := by simp [localRule,h,ha,hh]
        exact ih _ V o w (by rwa [completed_paid]) (hl.bit hd) he
      · contradiction
    | takeExpertBit =>
      simp only [ha] at he
      split at he
      · rename_i hh
        have hd : localRule P t z H o = .remember .expert (P.expertBit t z.2 H) := by
          simp [localRule,h,ha,hh]
        exact ih _ V o w (by rwa [completed_paid]) (hl.bit hd) he
      · contradiction
    | query i =>
      simp only [ha] at he
      split at he
      · rename_i hh
        have hd : localRule P t z H o = .ask i := by simp [localRule,h,ha,hh]
        have hm := ask P t z slot hp hc hl hd
        obtain ⟨k,L,hk,hL⟩ := ih _ V _ _ hc (hl.read hd _) he
        refine ⟨k+1,L,?_,hL⟩
        rw [stop]
        simpa only [not_abandoned,Bool.false_eq_true,ite_false,hm.1,hm.2,ite_true] using hk
      · contradiction
    | submit b =>
      have hd : localRule P t z H o = .submit b := by simp [localRule,h,ha]
      have hm := Private.submit P t z slot hc hl hd
      simp only [ha] at he
      split at he
      · rename_i hh
        cases he
        exact ⟨1,V,by simp only [stop,not_abandoned,Bool.false_eq_true,ite_false,hm,hc,hh,ite_true],rfl⟩
      · rename_i hh
        obtain ⟨k,L,hk,hL⟩ := ih _ (V ++ [.submitted b]) o w
          (by rw [completed_submitted,completed_submitted,hc]) (hl.block hd) he
        refine ⟨k+1,L,?_,by simpa [paidLength] using hL⟩
        rw [stop]
        simpa only [not_abandoned,Bool.false_eq_true,ite_false,hm,hc,hh] using hk

end
end PaperMath.Bridge.Private
