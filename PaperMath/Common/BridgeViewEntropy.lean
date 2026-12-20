module

public import PaperMath.Common.BridgeViewOpening

/-! B.39–B.46 for actual stage openings, prior truth, and the raw paid word, with no given replay map. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

abbrev Word (ι : Type*) := ι → ZMod 2
abbrev Key (ι : Type*) := Word ι → Bool

def prior (_x : Word ι) := 1 / (Fintype.card (Word ι):ℝ)

theorem prior_pos (x : Word ι) : 0 < prior x := by
  have h : 0 < (Fintype.card (Word ι):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold prior; positivity

theorem prior_sum : ∑ x : Word ι, prior x = 1 := by
  have h : 0 < (Fintype.card (Word ι):ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [prior,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

variable (z : Sample A E ι) (j : Fin m)

/-- A finite label representing exactly the reached-view partition of
the finite hidden alphabet for fixed tapes and noise. -/
def key (x y : Word ι) : Bool :=
  decide (X.earlier j y = X.earlier j x ∧ arrival X z y j.val = arrival X z x j.val)

theorem key_eq (x y : Word ι) :
    key X z j x = key X z j y ↔
      X.earlier j x = X.earlier j y ∧ arrival X z x j.val = arrival X z y j.val := by
  constructor
  · intro h
    have hx : key X z j y x = true := by rw [← h]; simp [key]
    exact of_decide_eq_true hx
  · rintro ⟨h₁,h₂⟩
    funext v
    simp only [key,h₁,h₂]

def full (x : Word ι) := decide (z ∈ X.G x (m-1))

def weight (x : Word ι) : ℝ := if (arrival X z x j.val).isSome then prior x else 0

theorem full_reaches (x : Word ι) (hx : z ∈ X.G x (m-1)) :
    (arrival X z x j.val).isSome = true := by
  cases hj : j.val with
  | zero => rfl
  | succ i =>
    obtain ⟨_,H,o,_,_,h⟩ := project X z x ⟨i,by omega⟩ hx
    change arrival X z x (i+1) = some _ at h
    rw [h]; rfl

theorem cut_le (x : Word ι) :
    cut prior (full X z) true x ≤ weight X z j x := by
  by_cases hx : z ∈ X.G x (m-1)
  · simp [cut,full,weight,hx,full_reaches X z j x hx]
  · simp only [cut,full,decide_eq_true_eq,ite_eq_right hx,weight]
    split
    · exact (prior_pos x).le
    · exact le_rfl

theorem decode :
    ∃ d : ↥(codes (raw X z)) × Word ι → Key ι, ∀ x, 0 < cut prior (full X z) true x →
      d (shown X.stage (raw X z) j.val x) = key X z j x := by
  let S := fun x : Word ι => z ∈ X.G x (m-1)
  let F := shown X.stage (raw X z) j.val
  let d := fun u => if h : ∃ x, S x ∧ F x = u then key X z j h.choose else fun _ => false
  refine ⟨d,?_⟩
  intro x hx
  have hs : S x := by
    by_contra h
    simp [S] at h
    simp [cut,full,h] at hx
  have h : ∃ y, S y ∧ F y = F x := ⟨x,hs,rfl⟩
  change d (F x) = _
  rw [show d (F x) = key X z j h.choose by simp only [d,dite_eq_left h]]
  obtain ⟨hy,hf⟩ := h.choose_spec
  have he : X.earlier j h.choose = X.earlier j x := congrArg Prod.snd hf
  have ht : raw X z h.choose = raw X z x := (label_eq _ _ _).mp (congrArg Prod.fst hf)
  exact (key_eq X z j _ _).mpr ⟨he,recover X z j _ _ hy hs he ht⟩

/-- The actual reached views and successful records discharge both
reconstruction hypotheses in the entropy chain. -/
theorem entropy_budget :
    ((1 - ∑ x, cut prior (full X z) false x) * Fintype.card ι -
      2 * (∑ x, prior x * (raw X z x).length) - 2) * Real.log 2 ≤
      totalViewEntropy X.stage (weight X z) (key X z) :=
  appendix_B46 X.stage (raw X z) prior (fun x => (prior_pos x).le) prior_sum
    (fun _ => rfl) (full X z) (weight X z) (key X z) (cut_le X z) (decode X z)

end Opening
end ViewTest

end
end PaperMath.Bridge
