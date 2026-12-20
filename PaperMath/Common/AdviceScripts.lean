module

public import PaperMath.Common.AdviceAverage

/-! H.25. Partition successful records by the exact finite paid word, including the empty word. Every compatible script determines the preceding expert replies. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open scoped Classical
open Observation
variable {ι β : Type*} {b : ℕ}
/-- Every length from zero to b is allowed, with no prefix condition. -/
abbrev Script (b : ℕ) := Σ n : Fin (b+1), Fin n.val → Bool

def encode (b : ℕ) (L : History β) : Script b :=
  ⟨⟨min (paidLength L) b,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    pack (min (paidLength L) b) L⟩

def exactWord (s : Script b) (L : History β) : Prop := paidLength L ≤ b ∧ encode b L = s

theorem script_card (b : ℕ) :
    Fintype.card (Script b) = ∑ j ∈ Finset.range (b+1), 2^j := by
  simp only [Script,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun j => 2^j) (b+1)

theorem script_sum (k : ℕ) : (∑ j ∈ Finset.range k, 2^j) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

theorem script_card_lt (b : ℕ) : Fintype.card (Script b) < 2^(b+1) := by
  rw [script_card]
  have he := script_sum (b+1)
  omega

theorem exact_length (s : Script b) (L : History β) (h : exactWord s L) :
    s.1.val = paidLength L := by
  rw [← h.2]
  exact min_eq_left h.1

theorem exact_bits (s : Script b) (L : History β) (h : exactWord s L) (i : Fin s.1.val) :
    (paidWord L)[i.val]? = some (s.2 i) := by
  obtain ⟨hk,rfl⟩ := h
  have hi : i.val < (paidWord L).length := by
    rw [paid_length]
    exact i.isLt.trans_le (min_le_left _ _)
  simp only [encode,pack,List.getElem?_eq_getElem hi,Option.getD_some]

theorem exact_recover (s : Script b) (L H : History β) (d : Bool)
    (he : exactWord s L) (h : H ++ [.paid .expert d] <+: L) :
    scripted s.2 H = d := by
  obtain ⟨hk,rfl⟩ := he
  exact recover L H d h (le_min le_rfl hk)

theorem exact_partition (b t : ℕ) (a : β) (v : Option (PrefixTrace ι β)) :
    accept (fun H => paidLength H ≤ b) t a v =
      ∑ s : Script b, accept (exactWord s) t a v := by
  cases v with
  | none => simp [accept]
  | some r =>
    cases r with
    | pending => simp [accept]
    | chosen u L o =>
      rw [Finset.sum_eq_single (encode b L)]
      · simp [accept,exactWord]
      · intro s _ hs
        simp [accept,exactWord,Ne.symm hs]
      · simp

end
end PaperMath.Transcript.Protocol
