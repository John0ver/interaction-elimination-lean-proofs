module

public import PaperMath.Common.BridgeLimitedCell
public import PaperMath.Common.BridgeChainLimit
public import PaperMath.Common.BridgeMajority

/-! Every deterministic majority test uses at most one observation per entry of the hypothetical array. The stopped ledger counts only the stages reached. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees GeometricStageExecution
variable {ι α β I : Type*}

theorem Test.join_height (g : α → Test ι β) (t : Test ι α) {d : ℝ}
    (hg : ∀ a, ((g a).height : ℝ) ≤ d) :
    ((t.join g).height : ℝ) ≤ t.height + d := by
  induction t with
  | out a => simpa only [join,height,Nat.cast_zero,zero_add] using hg a
  | ask i k ih =>
    simp only [join,height,Nat.cast_add,Nat.cast_one,Nat.cast_max]
    have h := max_le ((ih false).trans (add_le_add_left (le_max_left _ _) d))
      ((ih true).trans (add_le_add_left (le_max_right _ _) d))
    linarith only [h]

namespace Program
variable [Fintype α]

theorem Cap.chain {P : Program ι α} {Q : α → Program ι β} {c d : ℝ}
    (hp : P.Cap c) (hq : ∀ a, (Q a).Cap d) : (P.chain Q).Cap (c+d) := by
  simp only [Cap,Program.chain]
  apply Mix.every_bind
  intro i k
  exact (Test.join_height _ (P.law.val i)
    (Mix.table_every (fun a => (Q a).law)
      (f := fun _ t => (t.height : ℝ) ≤ d) hq k)).trans (add_le_add_left (hp i) d)

theorem Cap.map {P : Program ι α} {c : ℝ} (hp : P.Cap c) (g : α → β) :
    (P.map g).Cap c := by
  simpa only [Program.map,add_zero] using hp.chain (fun a => cap_pure (g a) (le_refl (0:ℝ)))

theorem cap_series (n : ℕ) (P : Fin n → Program ι α) {c : ℝ}
    (h : ∀ i, (P i).Cap c) : (series n P).Cap (n*c) := by
  induction n with
  | zero =>
    rw [series,Nat.cast_zero,zero_mul]
    exact cap_pure _ le_rfl
  | succ n ih =>
    rw [series,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*c)]
    apply (h 0).chain
    intro a
    exact (ih _ (fun i => h i.succ)).map _

theorem cap_array [Fintype I] (P : I → Program ι α) {c : ℝ}
    (h : ∀ i, (P i).Cap c) : (array P).Cap (Fintype.card I * c) :=
  (cap_series _ _ (fun i => h ((Fintype.equivFin I).symm i))).map _

theorem cap_symbol (i : ι) : (symbol i).Cap 1 := by
  apply Cap.map
  intro _
  change ((1:ℕ):ℝ) ≤ 1
  simp

theorem cap_majority [Fintype ι] (n : ℕ) :
    (majority ι n).Cap ((Fintype.card ι:ℝ) * n) := by
  apply Cap.map
  apply cap_array
  intro i
  simpa only [row,mul_one] using cap_series n (fun _ => symbol i) (fun _ => cap_symbol i)

end Program

namespace Majority
variable {ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

theorem cap (n : ℕ) : (lesson W n).policy.Capped ((Fintype.card ι:ℝ) * n) := by
  have h := (lesson W n).capped (d := fun j => (stageWidth W.stage j:ℝ) * n)
    (fun _ _ _ => Program.cap_majority _)
  rwa [← Finset.sum_mul,← Nat.cast_sum,stageWidth_sum] at h

end Majority

end
end PaperMath.Bridge
