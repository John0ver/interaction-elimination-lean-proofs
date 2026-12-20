module

public import PaperMath.Common.DesignDiagonal
public import PaperMath.Common.FeeWorkflow

/-! F.2. An expert can first recode the input. All other decisions and tapes are unchanged, including private abandonment. This is equality of the actual finite trace trees at arbitrary histories. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Fees
variable {ι β T U A E ρ κ : Type*} {m : ℕ}

def via (P : Rules ι β T A E) (f : U → T) : Rules ι β U A E where
  agent := P.agent
  parser := P.parser
  allowed := P.allowed
  expertBit := fun u => P.expertBit (f u)
  expertAbandons := fun u => P.expertAbandons (f u)

theorem via_comp {V : Type*} (P : Rules ι β T A E) (f : U → T) (g : V → U) :
    via (via P f) g = via P (f ∘ g) := rfl

theorem via_measurable [MeasurableSpace A] [MeasurableSpace E]
    {P : Rules ι β T A E} (hp : P.MeasurablePolicy) (f : U → T) :
    (via P f).MeasurablePolicy :=
  ⟨hp.action,fun u => hp.bit (f u),fun u => hp.abandon (f u)⟩

theorem via_trace (P : Rules ι β T A E) (f : U → T) (a : A) (u : U) (e : E)
    (truth : ℕ → β) (j n : ℕ) (H : History β) (o : List (ι × Bool)) :
    (via P f).actualTrace a u e truth j n H o =
      P.actualTrace a (f u) e truth j n H o := by
  induction n generalizing H o with
  | zero => rfl
  | succ n ih =>
    rw [Rules.actualTrace,Rules.actualTrace]
    simp only [show (via P f).expertAbandons u = P.expertAbandons (f u) from rfl,
      show (via P f).expertBit u = P.expertBit (f u) from rfl,
      show (via P f).agent = P.agent from rfl,show (via P f).parser = P.parser from rfl,
      show (via P f).allowed = P.allowed from rfl,ih]

theorem via_query (P : Rules ι β T A E) (f : U → T) (a : A) (u : U) (e : E)
    (truth : ℕ → β) (j n : ℕ) (H : History β) (o : List (ι × Bool)) :
    (via P f).actual a u e truth j n H o = P.actual a (f u) e truth j n H o := by
  rw [← Rules.actualTrace_erase,← Rules.actualTrace_erase,via_trace]

variable [Fintype ι]

def available (M : Matrix ρ ι (ZMod 2)) (R : Rules ι β (ι → ZMod 2) A E) : Prop :=
  ∃ P : Rules ι β (ρ → ZMod 2) A E, via P M.mulVec = R

theorem available_mono {M : Matrix ρ ι (ZMod 2)} {N : Matrix κ ι (ZMod 2)}
    (h : rowSpace M ≤ rowSpace N) (R : Rules ι β (ι → ZMod 2) A E) :
    available M R → available N R := by
  rintro ⟨P,rfl⟩
  obtain ⟨g,hg⟩ := RankLesson.convert_rows N M h
  refine ⟨via P g,?_⟩
  rw [via_comp,show (⇑g ∘ N.mulVec) = M.mulVec from funext hg]

theorem available_iff {M : Matrix ρ ι (ZMod 2)} {N : Matrix κ ι (ZMod 2)}
    (h : rowSpace M = rowSpace N) (R : Rules ι β (ι → ZMod 2) A E) :
    available M R ↔ available N R :=
  ⟨available_mono h.le R,available_mono h.ge R⟩

/-- The argument can impose any fixed conditions on the expanded protocol
and its label space. These may involve the noises, private measures, risk,
initial timing restrictions, legality of linear labels and actual charges. -/
def profiles (M : Matrix ρ ι (ZMod 2))
    (allowed : Submodule (ZMod 2) (ι → ZMod 2) →
      Rules ι β (ι → ZMod 2) A E → Profile ι → Prop) : Set (Profile ι) :=
  {f | ∃ R, available M R ∧ allowed (rowSpace M) R f}

theorem profiles_eq {M : Matrix ρ ι (ZMod 2)} {N : Matrix κ ι (ZMod 2)}
    (h : rowSpace M = rowSpace N)
    (allowed : Submodule (ZMod 2) (ι → ZMod 2) →
      Rules ι β (ι → ZMod 2) A E → Profile ι → Prop) :
    profiles M allowed = profiles N allowed := by
  ext f
  simp only [profiles,Set.mem_ofPred_eq,available_iff h,h]

theorem stacked_optimum [Fintype ρ] (M : Matrix ρ ι (ZMod 2)) (s : ι → Fin m)
    (allowed : Submodule (ZMod 2) (ι → ZMod 2) →
      Rules ι β (ι → ZMod 2) A E → Profile ι → Prop) :
    optimum (profiles (stacked M s) allowed) = optimum (profiles M allowed) :=
  congrArg optimum (profiles_eq (full M s) allowed)

end
end PaperMath.Design
