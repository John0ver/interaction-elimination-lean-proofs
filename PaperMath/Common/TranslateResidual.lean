module

public import PaperMath.Common.TranslateAverage

/-! F.7. Counting the points left after every maximal-intersection choice. -/
@[expose] public section
namespace PaperMath.TranslateAverage
noncomputable section
open scoped Classical
variable {H : Type*} [Fintype H] [AddCommGroup H] {n : ℕ}

def leftover (D U : Finset H) (v : Fin n → H) (k : ℕ) :=
  U.filter fun x => ∀ i : Fin n, i.val < k → x - v i ∉ D

def largest (D U : Finset H) (v : Fin n → H) :=
  ∀ i : Fin n, maximizes D (leftover D U v i.val) (v i)

omit [Fintype H] in
theorem start (D U : Finset H) (v : Fin n → H) : leftover D U v 0 = U := by
  simp [leftover]

omit [Fintype H] in
theorem advance (D U : Finset H) (v : Fin (n+1) → H) (k : ℕ) :
    leftover D U v (k+1) =
      leftover D (U \ hit D U (v 0)) (fun i : Fin n => v i.succ) k := by
  ext x
  simp only [leftover,Finset.mem_filter,Fin.forall_fin_succ,Fin.val_zero,
    Nat.zero_lt_succ,true_implies,Fin.val_succ,Nat.succ_lt_succ_iff,
    Finset.mem_sdiff,hit]
  tauto

theorem exists_largest (D U : Finset H) (n : ℕ) :
    ∃ v : Fin n → H, largest D U v := by
  induction n generalizing U with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := exists_max D U
    obtain ⟨w,hw⟩ := ih (U \ hit D U a)
    refine ⟨Fin.cons a w,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.val_zero,start,Fin.cons_zero] using ha
    | succ i =>
      rw [Fin.val_succ,advance]
      simpa only [Fin.cons_succ,Fin.cons_zero] using hw i

theorem remaining (D U : Finset H) (v : Fin n → H) (hv : largest D U v) :
    (leftover D U v n).card * (Fintype.card H)^n ≤ U.card * (Fintype.card H - D.card)^n := by
  induction n generalizing U with
  | zero => simp [start]
  | succ n ih =>
    have h0 := hv 0
    rw [Fin.val_zero,start] at h0
    let w : Fin n → H := fun i => v i.succ
    let R := U \ hit D U (v 0)
    have hw : largest D R w := by
      intro i
      have h := hv i.succ
      rw [Fin.val_succ,advance] at h
      exact h
    rw [advance,pow_succ,pow_succ,← mul_assoc]
    calc
      _ ≤ R.card * (Fintype.card H - D.card)^n * Fintype.card H :=
        Nat.mul_le_mul_right _ (ih R w hw)
      _ = R.card * Fintype.card H * (Fintype.card H - D.card)^n := by ring
      _ ≤ U.card * (Fintype.card H - D.card) * (Fintype.card H - D.card)^n :=
        Nat.mul_le_mul_right _ (residual h0)
      _ = _ := by ring

end
end PaperMath.TranslateAverage
