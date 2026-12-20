module

public import PaperMath.Common.ObservationLedger

/-! B.4–B.5. Signatures count only paid bits and ordered completion
markers. Requiring the last symbol to be a completion can only reduce the
set, so the enumeration includes every arrangement of the markers. -/
@[expose] public section
namespace PaperMath.SignatureCounting
noncomputable section
open Transcript.Protocol
open scoped Classical

abbrev Word := List SignatureEvent

def bitHeads (S : Finset Word) : Finset Word :=
  S.image (List.cons (.paid false)) ∪ S.image (List.cons (.paid true))

def words : ℕ → ℕ → Finset Word
  | 0, m => {List.replicate m .completion}
  | n+1, 0 => bitHeads (words n 0)
  | n+1, m+1 => (words (n+1) m).image (List.cons .completion) ∪ bitHeads (words n (m+1))

def shortWords (ℓ m : ℕ) : Finset Word :=
  (Finset.range (ℓ + 1)).biUnion (fun n => words n m)

def countBound (ℓ m : ℕ) : ℕ := 2 ^ (ℓ+1) * (ℓ + m).choose m

theorem bound_pos (ℓ m : ℕ) : 0 < countBound ℓ m :=
  Nat.mul_pos (by positivity) (Nat.choose_pos (by omega : m ≤ ℓ + m))

theorem bit_mem (S : Finset Word) {s : Word} (hs : s ∈ S) (b : Bool) :
    .paid b :: s ∈ bitHeads S := by
  cases b
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem paid_mem {n m : ℕ} {s : Word} (hs : s ∈ words n m) (b : Bool) :
    .paid b :: s ∈ words (n+1) m := by
  cases m with
  | zero => rw [words]; exact bit_mem _ hs b
  | succ m => rw [words]; exact Finset.mem_union_right _ (bit_mem _ hs b)

theorem completion_mem {n m : ℕ} {s : Word} (hs : s ∈ words n m) :
    .completion :: s ∈ words n (m+1) := by
  cases n with
  | zero => simp only [words,Finset.mem_singleton] at hs; simp [words, hs,List.replicate_succ]
  | succ n => rw [words]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)

theorem signature_mem {β : Type*} (H : History β) :
    signature H ∈ words (Observation.paidLength H) (completed H) := by
  induction H with
  | nil => simp [signature, Observation.paidLength, completed, words]
  | cons a H ih =>
    cases a with
    | paid p b =>
      simpa [signature,Observation.paidLength,completed] using paid_mem ih b
    | submitted b =>
      simpa [signature,Observation.paidLength,completed] using completion_mem ih

theorem card_bitHeads (S : Finset Word) : (bitHeads S).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem card_words (n m : ℕ) : (words n m).card ≤ 2^n * (n+m).choose m := by
  induction n generalizing m with
  | zero => simp [words]
  | succ n ih =>
    induction m with
    | zero =>
      rw [words]
      apply (card_bitHeads _).trans
      simpa [pow_succ'] using Nat.mul_le_mul_left 2 (ih 0)
    | succ m ih' =>
      rw [words]
      apply (Finset.card_union_le _ _).trans
      apply le_trans (Nat.add_le_add (Finset.card_image_le.trans ih')
        ((card_bitHeads _).trans (Nat.mul_le_mul_left 2 (ih (m+1)))))
      rw [show n+1+(m+1) = n+1+m+1 by omega, Nat.choose_succ_succ',
        show n+(m+1) = n+1+m by omega, pow_succ']
      exact le_of_eq (by ring)

theorem geometric_bound (ℓ : ℕ) :
    ∑ n ∈ Finset.range (ℓ+1), 2^n < (2:ℕ)^(ℓ+1) := by
  induction ℓ with
  | zero => norm_num
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (ℓ+1)]
    omega

theorem appendix_B5 (ℓ m : ℕ) :
    (shortWords ℓ m).card ≤ (∑ n ∈ Finset.range (ℓ+1), 2^n * (n+m).choose m) ∧
    (∑ n ∈ Finset.range (ℓ+1), 2^n * (n+m).choose m) < countBound ℓ m := by
  constructor
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun n _ => card_words n m))
  · calc
      _ ≤ ∑ n ∈ Finset.range (ℓ+1), 2^n * (ℓ+m).choose m := by
        refine Finset.sum_le_sum (fun n hn => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))
        have h := Finset.mem_range.mp hn
        omega
      _ < _ := by
        rw [← Finset.sum_mul]
        exact Nat.mul_lt_mul_of_pos_right (geometric_bound ℓ) (Nat.choose_pos (by omega))

theorem card_shortWords (ℓ m : ℕ) : (shortWords ℓ m).card ≤ countBound ℓ m :=
  (appendix_B5 ℓ m).1.trans (appendix_B5 ℓ m).2.le

end
end PaperMath.SignatureCounting
