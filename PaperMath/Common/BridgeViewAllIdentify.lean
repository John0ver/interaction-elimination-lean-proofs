module

public import PaperMath.Common.BridgeViewAllPath
public import PaperMath.Common.BridgeViewAllPartition

/-! Identify each terminal cost on every terminating path by bounded tests increasing to the actual quantity. -/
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

namespace EndView

/-- Select the indicator of a paid stage or the number of actual calls. -/
inductive Quantity
  | paid | queries

variable (d : Quantity) (j : Fin m)

def qty : ℝ × ℕ → ℝ := match d with
  | .paid => fun b => b.1
  | .queries => fun b => b.2

theorem qty_zero : qty d 0 = 0 := by cases d <;> simp [qty]

def expense (H : Public ι) (o : Reads ι) := qty d (both X j H o)

theorem expense_nn (H : Public ι) (o : Reads ι) : 0 ≤ expense X d j H o := by
  cases d with
  | paid => exact bitStage_nonneg H j
  | queries => exact Nat.cast_nonneg _

def capped (k : ℕ) (i : Fin m) : Pay ι ((k:ℝ)+1) where
  g q := min (expense X d i q.1 q.2) ((k:ℝ)+1)
  bounds q := ⟨le_min (expense_nn X d i _ _) (by positivity),min_le_right _ _⟩

theorem capped_mono {k l : ℕ} (h : k ≤ l) (q : State ι) :
    (capped X d k j).g q ≤ (capped X d l j).g q := by
  simp only [capped]
  gcongr

variable (x : Word ι) (z : Sample A E ι) (C : X.Ledger) {L : Public ι}

theorem stage_identification (hl : endpoint C x z L) :
    ∃ n, ∀ k, ∀ l, n ≤ l →
      path X x j.val (capped X d k j) l z =
      min (expense X d j L (C.reads x z)) ((k:ℝ)+1) := by
  obtain ⟨_,n,h⟩ := hl
  obtain ⟨K,r,hs,he,hz⟩ := at_stage X j z.1 x n [] [] z.2 (by simp [completed])
    (fun _ => by simp [both,bitStage,paidStages,tally]) h
  refine ⟨n,?_⟩
  intro k l hn
  have ht : stopped X z.1 x j.val l [] [] z.2 = some (K,r) :=
    Path.stable _ _ _ _ _ _ _ n l _ _ _ hs hn
  rw [path,ht,test]
  by_cases hc : completed K = j.val
  · simp only [hc,↓reduceIte,capped,expense,he]
  · have h0 : both X j L (C.reads x z) = 0 := he.symm.trans (hz hc)
    simp only [hc,↓reduceIte,expense,h0,qty_zero,min_eq_left (by positivity : 0 ≤ (k:ℝ)+1)]

theorem path_covered (hl : endpoint C x z L) (k n : ℕ) :
    path X x j.val (capped X d k j) n z ≤ expense X d j L (C.reads x z) := by
  obtain ⟨l,hl'⟩ := stage_identification X d j x z C hl
  cases hs : stopped X z.1 x j.val n [] [] z.2 with
  | none =>
    rw [path,hs,test]
    exact expense_nn _ _ _ _ _
  | some q =>
    have hh : stopped X z.1 x j.val (max n l) [] [] z.2 = some q :=
      Path.stable _ _ _ _ _ _ _ n _ _ _ _ hs (le_max_left _ _)
    have h := hl' k (max n l) (le_max_right _ _)
    rw [path,hh] at h
    rw [path,hs,h]
    exact min_le_left _ _

def paidOut (z : Sample A E ι) := ⨆ k, path X x j.val (capped X d k j) k z

theorem eventual_charge (hl : endpoint C x z L) :
    ∀ᶠ k in atTop, path X x j.val (capped X d k j) k z = expense X d j L (C.reads x z) := by
  obtain ⟨n,hn⟩ := stage_identification X d j x z C hl
  obtain ⟨l,hl'⟩ := exists_nat_gt (expense X d j L (C.reads x z))
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop l] with k hk hk'
  rw [hn k k hk,min_eq_left]
  linarith only [hl',show (l:ℝ) ≤ k by exact_mod_cast hk']

theorem paidOut_eq (hl : endpoint C x z L) : paidOut X d j x z = expense X d j L (C.reads x z) := by
  have hu (k) := path_covered X d j x z C hl k k
  obtain ⟨k,hk⟩ := (eventual_charge X d j x z C hl).exists
  apply le_antisymm (ciSup_le hu)
  rw [← hk]
  exact le_ciSup ⟨_,by rintro _ ⟨n,rfl⟩; exact hu n⟩ k

end EndView
end Opening
end ViewTest

end
end PaperMath.Bridge
