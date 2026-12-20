module

public import PaperMath.Common.SignatureCounting

/-! B.4–B.5. Count every marker arrangement exactly, including the overcount from allowing words that end in a paid bit. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript.Protocol SignatureCounting


namespace Arrangements

theorem length_bits (S : Finset Word) {n : ℕ} (h : ∀ s ∈ S, List.length s = n) :
    ∀ s ∈ bitHeads S, List.length s = n+1 := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs|hs <;>
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs <;> simp [h t ht]

theorem length_words (n m : ℕ) : ∀ s ∈ words n m, List.length s = n + m := by
  induction n generalizing m with
  | zero => simp [words]
  | succ n ih =>
    induction m with
    | zero => simpa [words] using length_bits _ (ih 0)
    | succ m ih' =>
      intro s hs
      rw [words] at hs
      rcases Finset.mem_union.mp hs with h|h
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
        rw [List.length_cons,ih' t ht,Nat.add_assoc (n+1) m 1]
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          length_bits _ (ih (m+1)) s h

theorem inject (c : SignatureEvent) : Function.Injective (List.cons c) := by
  intro s t h
  exact (List.cons.inj h).2

theorem separate (S T : Finset Word) {c d : SignatureEvent} (hne : c ≠ d) :
    Disjoint (S.image (List.cons c)) (T.image (List.cons d)) := by
  rw [Finset.disjoint_left]
  intro s hs ht
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp ht
  exact hne (List.cons.inj hw).1.symm

theorem exact_bits (S : Finset Word) : (bitHeads S).card = 2 * S.card := by
  rw [bitHeads,Finset.card_union_of_disjoint (separate _ _ (by simp)),
    Finset.card_image_of_injective _ (inject _),Finset.card_image_of_injective _ (inject _),two_mul]

theorem exact_words (n m : ℕ) : (words n m).card = 2^n * (n+m).choose m := by
  induction n generalizing m with
  | zero => simp [words]
  | succ n ih =>
    induction m with
    | zero => simp [words,exact_bits,ih,pow_succ']
    | succ m ih' =>
      have hd : Disjoint ((words (n+1) m).image (List.cons .completion))
          (bitHeads (words n (m+1))) :=
        Finset.disjoint_union_right.mpr ⟨separate _ _ (by simp),separate _ _ (by simp)⟩
      rw [words,Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (inject _),exact_bits,ih',ih,
        show n+1+(m+1) = n+1+m+1 by omega,Nat.choose_succ_succ',
        show n+(m+1) = n+1+m by omega,pow_succ']
      ring

theorem exact_short (ℓ m : ℕ) :
    (shortWords ℓ m).card = ∑ n ∈ Finset.range (ℓ+1), 2^n * (n+m).choose m := by
  have h : Set.PairwiseDisjoint (↑(Finset.range (ℓ+1)) : Set ℕ) (fun n => words n m) := by
    intro n _ k _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro s hn hk
    have h₁ := length_words n m s hn
    have h₂ := length_words k m s hk
    omega
  rw [shortWords,Finset.card_biUnion h]
  simp only [exact_words]

end Arrangements

end
end PaperMath.Bridge
