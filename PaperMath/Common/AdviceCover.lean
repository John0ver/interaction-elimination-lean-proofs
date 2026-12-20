module

public import PaperMath.Common.AdviceReplay
public import PaperMath.Common.SingleTrace

/-! One-block coverage by finitely many possible expert reply
functions, at fixed original private tapes. No index distribution
is assumed. The result applies to H.3 and J.4. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open Transcript Transcript.Protocol Advice MeasureTheory Filter
open scoped Classical Topology
variable {ι ρ A E κ : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E 1)

def Cover (keep : Public ι → Prop) (g : E → κ → Public ι → Bool) : Prop :=
  ∀ x e L, keep L → ∃ i, ∀ H,
    H ++ [.paid .expert (X.P.expertBit (X.M.mulVec x) e H)] <+: L →
    g e i H = X.P.expertBit (X.M.mulVec x) e H

def capped (b : ℕ) (H : Public ι) := paidLength H ≤ b

theorem scripts_cover (b : ℕ) :
    X.Cover (capped b) (fun _ (s : Fin b → Bool) => scripted s) := by
  intro x e L h
  exact ⟨pack b L,fun H hh => recover L H _ hh h⟩

variable [Fintype κ] {keep : Public ι → Prop} {g : E → κ → Public ι → Bool}

abbrev adviceMean (keep : Public ι → Prop) (t n : ℕ) (x : ι → ZMod 2) (ae : A × E) :=
  (X.P.actualTrace ae.1 (X.M.mulVec x) ae.2 (X.answer x) 0 n [] []).mean X.p
    (observedBits x) (accept keep t (X.answer x 0))

theorem cover_mean (hc : X.Cover keep g) (e : E) (a : A) (t n : ℕ) (x : ι → ZMod 2) :
    X.adviceMean keep t n x (a,e) ≤
      ∑ i, ((X.P.fixed (g e i)).actualTrace a () () (X.answer 0) 0 n [] []).mean
        X.p (observedBits x) (accept keep t (X.answer x 0)) := by
  refine QueryTree.mean_union X.nonnegative X.le_one _ _
    (fun i => (X.P.fixed (g e i)).actualTrace a () () (X.answer 0) 0 n [] []) _
    (fun v => (accept_bounds _ _ _ v).2) (fun v => (accept_bounds _ _ _ v).1) ?_
  intro w h
  obtain ⟨L,v,he,hk,_⟩ := accept_spec h
  obtain ⟨i,hi⟩ := hc x e L hk
  exact ⟨i,(X.P.fixed_replay a (X.M.mulVec x) e (X.answer x) (X.answer 0) n w
    (observedBits x) L v (g e i) hi he).trans he.symm⟩

theorem cover_tapes (hr : 0 < (Fintype.card ι:ℝ)) (hc : X.Cover keep g)
    (t n : ℕ) (ae : A × E) :
    (∑ x, X.adviceMean keep t n x ae) ≤
      Fintype.card κ * (envelope (Fintype.card ι) t * Fintype.card (ι → ZMod 2)) := by
  apply le_trans (Finset.sum_le_sum fun x _ => X.cover_mean hc ae.2 ae.1 t n x)
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (X.P.fixed (g ae.2 i)).single_tree ae.1 () () (X.answer 0) n t X.stage X.u keep
      hr X.low X.high
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h

end
end PaperMath.Observation.Experiment
