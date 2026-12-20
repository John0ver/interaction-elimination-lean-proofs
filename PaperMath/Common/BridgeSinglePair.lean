module

public import PaperMath.Common.BridgeSinglePast

/-! H.2. At each starting view the conditional law is invariant under the current flip. In particular, both bit values have mass one half. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter Observation Observation.Experiment TranscriptEntropy FiniteConditioning


namespace Single
open ViewTest ViewTest.Opening ViewTest.Opening.EndView
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)
variable (v : Point A E ι m) (i : ι) (hM : X.M = 0) (hi : X.stage i = v.2.1)

abbrev post := law (key X v.1 v.2.1) v.2.2

include hM hi in
theorem flip_integral (g : Word ι → ℝ) :
    (∫ y, g (changeBit i y) ∂post X v) = ∫ y, g y ∂post X v := by
  let f := key X v.1 v.2.1
  unfold post
  rw [integrate_law,integrate_law]
  refine Eq.trans ?_ (Equiv.sum_comp (changeBit i) (fun y =>
    conditional prior f id (f v.2.2) y * g y))
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [f]
  rw [Opening.atom,Opening.atom,flip_key X y v.2.1 hM v.1 i hi]
  rfl

omit [Fintype ι] in
theorem two_values (x y : Word ι) :
    y i = x i ∨ y i = changeBit i x i := by
  exact (by decide : ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b) _ _ _ (change_self x i)

include hM hi in
theorem pair_mean (g : Word ι → ℝ) (hg : ∀ y z, y i = z i → g y = g z) (x : Word ι) :
    (∫ y, g y ∂post X v) = (g x + g (changeBit i x))/2 := by
  have h (y : Word ι) : g y + g (changeBit i y) = g x + g (changeBit i x) := by
    rcases two_values i x y with h | h
    · have h' := (two_values i x (changeBit i y)).resolve_left
        (fun he => change_self y i (h.trans he.symm))
      rw [hg y x h,hg _ _ h']
    · have h' := (two_values i x (changeBit i y)).resolve_right
        (fun he => change_self y i (h.trans he.symm))
      rw [hg y _ h,hg _ _ h',add_comm]
  have H : (∫ y, g y + g (changeBit i y) ∂post X v) = g x + g (changeBit i x) := by
    simp_rw [h]
    simp
  rw [integral_add Integrable.of_finite Integrable.of_finite,flip_integral X v i hM hi] at H
  linarith

include hM hi in
theorem uniform_bit (b : ZMod 2) : (post X v).real {y | y i = b} = 1/2 := by
  let g := fun y : Word ι => if y i = b then (1 : ℝ) else 0
  have h := pair_mean X v i hM hi g (by intro y z he; simp [g,he]) (fun _ => b)
  have hn := (change_self (fun _ => b) i).symm
  change changeBit i (fun _ => b) i ≠ b at hn
  have h0 : g = Set.indicator {y : Word ι | y i = b} (fun _ => (1:ℝ)) := by
    funext y; simp [g,Set.indicator]
  rw [h0,integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,smul_eq_mul,
    mul_one,← h0] at h
  simpa [g,hn] using h
end Single

end
end PaperMath.Bridge
