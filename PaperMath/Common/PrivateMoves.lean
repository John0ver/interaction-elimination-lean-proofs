module

public import PaperMath.Common.PrivateMeasurable

/-! On every successful finite trace the private replay reaches the same submission and exactly the same sequence of reads. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

variable (x : ι → Bool) (P : Rules ι β T A E) (t : T) (z : A × E) (slot : ι → ℕ)
  (u : ℕ → β) {H V : History β} {o : Reads ι}

theorem ask {i : ι} (hp : P.LocalQueries slot) (hc : completed V = completed H)
    (hl : Link (localRule P t) z H o) (ha : localRule P t z H o = .ask i) :
    (rules P t slot).agent z V o = .query i ∧ (rules P t slot).allowed V i = true := by
  have he := hl.local_move (some (.inl i)) (by simp [scan,ha])
  exact ⟨by simp only [rules,hc,he,outward],
    decide_eq_true ((hp H i (legal P t z H o i ha)).trans hc.symm)⟩

theorem submit {b : β} (hc : completed V = completed H)
    (hl : Link (localRule P t) z H o) (ha : localRule P t z H o = .submit b) :
    (rules P t slot).agent z V o = .submit b := by
  have he := hl.local_move (some (.inr b)) (by simp [scan,ha])
  simp only [rules,hc,he,outward]

theorem abandon (hc : completed V = completed H)
    (hl : Link (localRule P t) z H o) (ha : localRule P t z H o = .abandon) :
    (rules P t slot).agent z V o = .abandon := by
  have he := hl.local_move none (by simp [scan,ha])
  simp only [rules,hc,he,outward]

theorem not_abandoned (V : History β) :
    (rules P t slot).expertAbandons t () V = false := rfl

theorem transfer (hp : P.LocalQueries slot) (j n : ℕ) (H V : History β)
    (o : Reads ι) (w : Noise ι) (hc : completed V = completed H)
    (hl : Link (localRule P t) z H o) {b : β} {K : History β} {r : Reads ι}
    (he : (Solo.run (localRule P t) z u j n H o).evaluate x w = some (.chosen b K r)) :
    ∃ k L, ((rules P t slot).actualTrace z t () u j k V o).evaluate x w =
      some (.chosen b L r) := by
  induction n generalizing H V o w with
  | zero => simp [Solo.run,QueryTree.evaluate] at he
  | succ n ih =>
    rw [Solo.run] at he
    cases ha : localRule P t z H o with
    | remember a v =>
      simp only [ha] at he
      exact ih _ V o w (by rwa [completed_paid]) (hl.bit ha) he
    | abandon | stall => simp [ha,QueryTree.evaluate] at he
    | ask i =>
      simp only [ha,QueryTree.evaluate] at he
      obtain ⟨k,L,hk⟩ := ih H V _ _ hc (hl.read ha _) he
      obtain ⟨h1,h2⟩ := ask P t z slot hp hc hl ha
      exact ⟨k+1,L,by simpa only [Rules.actualTrace,not_abandoned,Bool.false_eq_true,
        ite_false,h1,h2,ite_true,QueryTree.evaluate] using hk⟩
    | submit v =>
      have hm := submit P t z slot hc hl ha
      simp only [ha] at he
      by_cases hj : completed H = j
      · rw [ite_eq_left hj,QueryTree.evaluate] at he
        cases he
        exact ⟨1,V,by simp [Rules.actualTrace,not_abandoned,hm,hc,hj,QueryTree.evaluate]⟩
      rw [ite_eq_right hj] at he
      split at he
      · rename_i hu
        obtain ⟨k,L,hk⟩ := ih _ (V ++ [.submitted v]) o w
          (by rw [completed_submitted,completed_submitted,hc]) (hl.block ha) he
        refine ⟨k+1,L,?_⟩
        rw [Rules.actualTrace]
        simp only [not_abandoned,Bool.false_eq_true,ite_false,hm,hc,hj,hu,ite_true]
        simpa only [hu] using hk
      · contradiction

end
end PaperMath.Bridge.Private
