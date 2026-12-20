module

public import PaperMath.Common.StageEvidence

/-! A bounded score for B.6. Expensive and unsuccessful finite traces
carry the empty word. The score is only a test on an observed prefix.
All later averages use the original success event and actual ledger. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open MeasureTheory Filter Transcript Transcript.Protocol TranscriptEntropy
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ A E m)

section Scores
omit [Fintype ι]
variable {β : Type*}

def stageCost (L : ℝ) (H : History β) (o : List (ι × Bool)) : ℝ :=
  2 * (paidLength H : ℝ) + (4/L) * o.length

theorem stageCost_nonneg {L : ℝ} (hL : 0 < L) (H : History β) (o : List (ι × Bool)) :
    0 ≤ stageCost L H o := by unfold stageCost; positivity

def score (L R : ℝ) (u : β) : Option (PrefixTrace ι β) → ℝ
  | some (.chosen b H o) =>
    if b = u ∧ stageCost L H o ≤ R then 1 - stageCost L H o / R else 0
  | _ => 0

def rawWord (L R : ℝ) (u : β) : Option (PrefixTrace ι β) → List Bool
  | some (.chosen b H o) =>
    if b = u ∧ stageCost L H o ≤ R then paidWord H else []
  | _ => []

theorem score_bounds {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (u : β)
    (v : Option (PrefixTrace ι β)) : 0 ≤ score L R u v ∧ score L R u v ≤ 1 := by
  match v with
  | none | some .pending => simp [score]
  | some (.chosen b H o) =>
    rw [score]
    split_ifs with h
    · exact ⟨sub_nonneg.mpr ((div_le_one hR).mpr h.2),
        sub_le_self _ (div_nonneg (stageCost_nonneg hL H o) hR.le)⟩
    · norm_num

theorem score_abs {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (u : β)
    (v : Option (PrefixTrace ι β)) : |score L R u v| ≤ 1 := by
  rw [abs_of_nonneg (score_bounds hL hR u v).1]
  exact (score_bounds hL hR u v).2

theorem score_zero (L R : ℝ) (u : β) (v : Option (PrefixTrace ι β))
    (h : ∀ H o, v ≠ some (.chosen u H o)) : score L R u v = 0 := by
  match v with
  | none | some .pending => rfl
  | some (.chosen b H o) =>
    have hn : b ≠ u := fun e => h H o (by rw [e])
    simp [score,hn]

theorem score_cases (L R : ℝ) (u : β) (v : Option (PrefixTrace ι β)) :
    (score L R u v = 0 ∧ rawWord L R u v = []) ∨
    ∃ H o, v = some (.chosen u H o) ∧ rawWord L R u v = paidWord H ∧
      score L R u v = 1 - stageCost L H o / R := by
  match v with
  | none | some .pending => exact Or.inl ⟨rfl,rfl⟩
  | some (.chosen b H o) =>
    by_cases he : b = u ∧ stageCost L H o ≤ R
    · exact Or.inr ⟨H,o,by rw [he.1],by rw [rawWord,ite_eq_left he],
        by rw [score,ite_eq_left he]⟩
    · exact Or.inl ⟨by rw [score,ite_eq_right he], by rw [rawWord,ite_eq_right he]⟩

end Scores

abbrev token (L R : ℝ) (k : ℕ) (z : Sample A E ι) (x : ι → ZMod 2) : List Bool :=
  rawWord L R (X.answer x (m-1)) (X.tr k z x (m-1))

abbrev credit (L R : ℝ) (k : ℕ) (z : Sample A E ι) (x : ι → ZMod 2) : ℝ :=
  score L R (X.answer x (m-1)) (X.tr k z x (m-1))

theorem pathwise_charge {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hm : (m:ℝ) ≤ R)
    (k : ℕ) (z : Sample A E ι) (x : ι → ZMod 2) :
    2 * ((X.token L R k z x).length:ℝ) +
      10 * (∑ j, miss (X.accurate k z (X.token L R k z) j) x) +
      10 * R * X.credit L R k z x ≤
      10 * R + 10 * Real.exp (L/2) * ∑ j, X.factor k z x j := by
  rcases score_cases L R (X.answer x (m-1)) (X.tr k z x (m-1)) with
    ⟨hs,ht⟩ | ⟨H,o,he,ht,hs⟩
  · have hu : ∑ j, miss (X.accurate k z (X.token L R k z) j) x ≤ (m:ℝ) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => miss_le_one (X.accurate k z (X.token L R k z) j) x))
    have hn : 0 ≤ ∑ j, X.factor k z x j :=
      Finset.sum_nonneg fun j _ => (X.factor_bounds k z x j).1
    change X.credit L R k z x = 0 at hs
    change X.token L R k z x = [] at ht
    rw [hs,ht,List.length_nil,Nat.cast_zero]
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith
  · change X.token L R k z x = paidWord H at ht
    change X.credit L R k z x = _ at hs
    have h := X.total_misses k z (X.token L R k z) x H o he ht hL
    have heq : 10 * R * X.credit L R k z x = 10 * R - 10 * stageCost L H o := by
      rw [hs]
      field_simp
    rw [heq,ht,paid_length]
    unfold stageCost
    linarith [Nat.cast_nonneg (paidLength H) (α := ℝ)]

theorem slice_bound {L : ℝ} (hL : 0 < L) (hr : 0 < (Fintype.card ι:ℝ))
    (hm : (m:ℝ) ≤ Fintype.card ι) (hw : ∀ j, stageWidth X.stage j ≤ 4)
    (k : ℕ) (z : Sample A E ι) :
    10 * (Fintype.card ι:ℝ) * (∑ x, X.credit L (Fintype.card ι) k z x) -
      10 * Real.exp (L/2) * (∑ j, ∑ x, X.factor k z x j) ≤
      (1 + (m:ℝ)/32 + 9 * Fintype.card ι) * Fintype.card (ι → ZMod 2) := by
  let T := X.token L (Fintype.card ι) k z
  have hh := uniform_hit_bound X.stage hw T (X.accurate k z T) (X.accurate_unique k z T)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => X.pathwise_charge hL hr hm k z x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hs
  rw [Finset.sum_comm (f := fun j x => X.factor k z x j)]
  unfold T at hh
  linarith only [hh,hs]

end
end PaperMath.Observation.Experiment
