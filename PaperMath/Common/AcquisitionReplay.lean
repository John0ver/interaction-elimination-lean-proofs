module

public import PaperMath.Common.StageReplay
public import PaperMath.Common.PaidEntropy

/-! H.4–H.6. The analyst keeps the chronological binary entries only.
On a successful run the private agent tape and these entries suffice
to reproduce every submission. No decoder needs the expert tape. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol.Rules
noncomputable section
open scoped Classical
variable {ι β T A E : Type*} (P : Rules ι β T A E) (a : A)

def replay (k : ℕ) : ℕ → History β → List (ι × Bool) → List Bool → Option β
  | 0, _, _, _ => none
  | n+1, H, o, bits =>
    match P.agent a H o with
    | .query i => match bits with
      | b :: rest => replay k n H (o ++ [(i,b)]) rest
      | [] => none
    | .sendBit b => replay k n (H ++ [.paid .agent b]) o bits.tail
    | .takeExpertBit => match bits with
      | b :: rest => replay k n (H ++ [.paid .expert b]) o rest
      | [] => none
    | .submit b => if completed H = k then some b
        else replay k n (H ++ [.submitted b]) o bits
    | .abandon | .stall => none

theorem appendix_H4 (t : T) (e : E) (u : ℕ → β) (j n : ℕ) (H : History β)
    (o : List (ι × Bool)) (w : ℕ → ι → Bool) (x : ι → Bool) (L : History β)
    (v : List (ι × Bool)) (hH : completed H ≤ j)
    (he : (P.actualTrace a t e u j n H o).evaluate x w = some (.chosen (u j) L v)) :
    ∃ bits : List Bool, (paidWord H).length + o.length + bits.length =
        (paidWord L).length + v.length ∧
      ∀ N ≥ n, ∀ k, completed H ≤ k → k ≤ j → P.replay a k N H o bits = some (u k) := by
  induction n generalizing H o w with
  | zero => simp [actualTrace,QueryTree.evaluate] at he
  | succ n ih =>
    rw [actualTrace] at he
    split at he
    · contradiction
    cases ha : P.agent a H o with
    | query i =>
      simp only [ha] at he
      split at he
      · rw [QueryTree.evaluate] at he
        obtain ⟨bits,hb,hd⟩ := ih _ _ _ hH he
        refine ⟨(x i ^^ w 0 i) :: bits,?_,?_⟩
        · simp only [List.length_cons,List.length_append,List.length_nil] at hb ⊢
          omega
        · rintro (_|N) hN k hk hkj
          · omega
          · simp only [replay,ha]
            exact hd N (by omega) k hk hkj
      · contradiction
    | sendBit b =>
      simp only [ha] at he
      split at he
      · obtain ⟨bits,hb,hd⟩ := ih _ _ _ (by rw [completed_paid]; exact hH) he
        rw [completed_paid] at hd
        refine ⟨b :: bits,?_,?_⟩
        · simp [paidWord] at hb ⊢
          omega
        · rintro (_|N) hN k hk hkj
          · omega
          · simp only [replay,ha,List.tail_cons]
            exact hd N (by omega) k hk hkj
      · contradiction
    | takeExpertBit =>
      simp only [ha] at he
      split at he
      · obtain ⟨bits,hb,hd⟩ := ih _ _ _ (by rw [completed_paid]; exact hH) he
        rw [completed_paid] at hd
        refine ⟨P.expertBit t e H :: bits,?_,?_⟩
        · simp [paidWord] at hb ⊢
          omega
        · rintro (_|N) hN k hk hkj
          · omega
          · simp only [replay,ha]
            exact hd N (by omega) k hk hkj
      · contradiction
    | submit b =>
      simp only [ha] at he
      split at he
      · rename_i hj
        simp only [QueryTree.evaluate,Option.some.injEq,PrefixTrace.chosen.injEq] at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        refine ⟨[],by simp,?_⟩
        rintro (_|N) hN k hk hkj
        · omega
        · have hk' : k = j := by omega
          subst k
          simp [replay,ha,hj]
      · split at he
        · rename_i heq
          obtain ⟨bits,hb,hd⟩ := ih _ _ _ (by rw [completed_submitted]; omega) he
          rw [completed_submitted] at hd
          refine ⟨bits,?_,?_⟩
          · simpa [paidWord] using hb
          · rintro (_|N) hN k hk hkj
            · omega
            · simp only [replay,ha]
              split_ifs with he'
              · rw [heq,he']
              · exact hd N (by omega) k (by omega) hkj
        · contradiction
    | abandon | stall => simp [ha,QueryTree.evaluate] at he

end
end PaperMath.Transcript.Protocol.Rules
