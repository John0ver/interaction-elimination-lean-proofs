module

public import PaperMath.Common.BridgeViewAllInclude
public import PaperMath.Common.BridgeViewAllTotals
public import PaperMath.Common.BridgeViewAllPast
public import PaperMath.Appendix.H1

/-! H.4. The actual chronological binary word on all paths, including every absorbing failure. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter ViewTest.Opening ViewTest.Opening.EndView
variable {ι β ρ A E : Type*} {m : ℕ}

namespace Report
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

variable (t : A × E) (x : Word ι)

/-- Chronological sequence of charged bits and noisy responses. The
raw word has no indicators for direction, queries or submissions. -/
def logWord (j : ℕ) : ℕ → Public ι → Reads ι → Noise ι → List Bool
  | 0, _, _, _ => []
  | n+1, H, o, w =>
    if X.P.expertAbandons (X.M.mulVec x) t.2 H then [] else
    match X.P.agent t.1 H o with
    | .query i => if X.P.allowed H i then
        let b := Bool.xor (observedBits x i) (w 0 i)
        b :: logWord j n H (o ++ [(i,b)]) (fun l => w (l+1))
      else []
    | .sendBit b => if X.P.parser H = .agent then
        b :: logWord j n (H ++ [.paid .agent b]) o w else []
    | .takeExpertBit => if X.P.parser H = .expert then
        let b := X.P.expertBit (X.M.mulVec x) t.2 H
        b :: logWord j n (H ++ [.paid .expert b]) o w else []
    | .submit b => if completed H = j ∨ b ≠ X.answer x (completed H) then []
        else logWord j n (H ++ [.submitted b]) o w
    | .abandon | .stall => []

variable (j n : ℕ) (H : Public ι) (o : Reads ι) (w : Noise ι)
    {K : Public ι} {u : Reads ι}

/-- H.4 even when a run ends by an incorrect submission or abandonment. -/
theorem length_and_stable (hs : stopped X t x j n H o w = some (K,u)) :
    paidLength H + o.length + (logWord X t x j n H o w).length = paidLength K + u.length ∧
    ∀ l ≥ n, logWord X t x j l H o w = logWord X t x j n H o w := by
  induction n generalizing H o w with
  | zero => contradiction
  | succ n ih =>
    unfold stopped at hs
    rw [Path.stop] at hs
    split at hs
    · rename_i hab
      cases hs
      refine ⟨by simp [logWord,hab],?_⟩
      rintro (_|l) hl
      · omega
      simp [logWord,hab]
    rename_i hab
    cases ha : X.P.agent t.1 H o with
    | query i =>
      simp only [ha] at hs
      split at hs
      · rename_i hi
        obtain ⟨he,hst⟩ := ih _ _ _ hs
        constructor
        · simp only [logWord,hab,ha,hi,Bool.false_eq_true,↓reduceIte,List.length_cons]
          simp only [List.length_append,List.length_singleton] at he
          omega
        rintro (_|l) hl
        · omega
        simp only [logWord,hab,ha,hi,↓reduceIte,hst l (by omega)]
      · contradiction
    | sendBit b | takeExpertBit =>
      simp only [ha] at hs
      split at hs
      · rename_i hi
        obtain ⟨he,hst⟩ := ih _ _ _ hs
        constructor
        · simp [paidLength] at he
          simp only [logWord,hab,ha,hi,Bool.false_eq_true,↓reduceIte,List.length_cons]
          unfold paidLength
          omega
        rintro (_|l) hl
        · omega
        simp only [logWord,hab,ha,hi,↓reduceIte,hst l (by omega)]
      · contradiction
    | submit b =>
      simp only [ha] at hs
      split at hs
      · rename_i hi
        cases hs
        refine ⟨by simp [logWord,hab,ha,hi],?_⟩
        rintro (_|l) hl
        · omega
        simp [logWord,hab,ha,hi]
      · rename_i hi
        obtain ⟨he,hst⟩ := ih _ _ _ hs
        constructor
        · simpa [logWord,hab,ha,hi,paidLength] using he
        rintro (_|l) hl
        · omega
        simp [logWord,hab,ha,hi,hst l (by omega)]
    | abandon =>
      simp only [ha] at hs
      cases hs
      refine ⟨by simp [logWord,hab,ha],?_⟩
      rintro (_|l) hl
      · omega
      simp [logWord,hab,ha]
    | stall => simp [ha] at hs

end Report

end
end PaperMath.Bridge
