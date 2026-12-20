module

public import PaperMath.Common.SignatureEvents

/-! The record cells of B.22 and B.35. Each alternative has its own
existentially chosen future. No future transcript is prescribed. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open Transcript.Protocol SignatureCounting FiniteConditioning
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}

def recordCell (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (j : Fin m)
    (a : ι → ZMod 2) (accept : (ρ → ZMod 2) → Prop) :
    Set ({i // (stage i).val = j.val} → ZMod 2) :=
  {b | ∃ y : ι → ZMod 2, (∀ i, (stage i).val < j.val → a i = y i) ∧
    currentRestriction stage j.val y = b ∧ accept (M.mulVec y)}

theorem recordCell_saturated (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) (j : Fin m)
    (a : ι → ZMod 2) (accept : (ρ → ZMod 2) → Prop) :
    Saturated (recordCell M stage j a accept)
      (orthogonal (stageKnowledge (rowSpace M) stage j.val)) := by
  rintro _ ⟨y,hprev,rfl,haccept⟩ v hv
  obtain ⟨y',he,hpast,hv'⟩ := kernel_alternative M stage y j v hv
  refine ⟨y',fun i hi => (hprev i hi).trans (hpast i hi),funext hv',?_⟩
  rwa [← he]

/-- Reindex the actual counts on the ambient coordinates where the current
answers differ. Coordinates after the block never occur in the sum. -/
theorem sum_current_difference (stage : ι → Fin m) (j : Fin m) (x y : ι → ZMod 2) (f : ι → ℝ) :
    (∑ i ∈ differingCoordinates (currentRestriction stage j.val x)
      (currentRestriction stage j.val y), f i.val) =
      ∑ i ∈ Finset.univ.filter (fun i => (stage i).val = j.val ∧ x i ≠ y i), f i := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property,(Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    obtain ⟨_,hj,hn⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩
  · intros
    rfl

theorem exists_difference (stage : ι → Fin m) (j : Fin m) (x y : ι → ZMod 2)
    (hne : currentRestriction stage j.val y ≠ currentRestriction stage j.val x) :
    ∃ i, (stage i).val = j.val ∧ x i ≠ y i := by
  by_contra! he
  exact hne (funext fun i => (he i.val i.property).symm)

namespace Experiment
variable [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

abbrev compatibility (j : Fin m) (a : ι → ZMod 2) (s : Word) :=
  X.P.alpha X.privateE (X.answer a) j.val s

theorem compatibility_congr (j : Fin m) (a a' : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = a' i) :
    X.compatibility j a s = X.compatibility j a' s :=
  X.P.alpha_previous X.privateE (X.answer a) (X.answer a') j.val
    (earlier_answers X.stage X.u a a' j.val ha) s

theorem q_le_compatibility (j : Fin m) (x : ι → ZMod 2) (s : Word) :
    X.q x s ≤ X.compatibility j x s (X.M.mulVec x) :=
  X.P.q_le_alpha X.privateA X.privateE X.nonnegative X.le_one _ _ _ _ (by omega) _ _

def thresholdCell (η : ℝ) (j : Fin m) (a : ι → ZMod 2) (s : Word) :=
  recordCell X.M X.stage j a (fun t => η ≤ X.compatibility j a s t)

theorem thresholdCell_saturated (η : ℝ) (j : Fin m) (a : ι → ZMod 2) (s : Word) :
    Saturated (X.thresholdCell η j a s)
      (orthogonal (stageKnowledge (rowSpace X.M) X.stage j.val)) :=
  recordCell_saturated X.M X.stage j a _

theorem thresholdCell_root (η : ℝ) (j : Fin m) (a x : ι → ZMod 2) (s : Word)
    (ha : ∀ i, (X.stage i).val < j.val → a i = x i) (hq : η ≤ X.q x s) :
    currentRestriction X.stage j.val x ∈ X.thresholdCell η j a s := by
  refine ⟨x,ha,rfl,?_⟩
  rw [X.compatibility_congr j a x s ha]
  exact hq.trans (X.q_le_compatibility j x s)

end Experiment
end
end PaperMath.Observation
