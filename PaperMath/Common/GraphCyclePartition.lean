module

public import PaperMath.Common.GraphHeavy

/-! L.29. Decompose even supports into edge-disjoint simple circuits and sum the signed changes of Hamming weight. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem EvenSet.partition {F : Edges r} (hF : EvenSet D F) :
    ∃ B : Finset (Edges r), (∀ C ∈ B, C ⊆ F ∧ Circuit D C) ∧
      (B : Set (Edges r)).PairwiseDisjoint (fun C => C) ∧ B.biUnion (fun C => C) = F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hf : F.Nonempty
    · obtain ⟨C,hc,h⟩ := even_subset hf hF
      obtain ⟨e,he⟩ := h.1
      have hs : F \ C ⊂ F :=
        ⟨Finset.sdiff_subset,fun ht => (Finset.mem_sdiff.mp (ht (hc he))).2 he⟩
      obtain ⟨B,hB,hd,hu⟩ := ih _ hs (hF.diff h.2.1 hc)
      have hdj (T) (hT : T ∈ B) : Disjoint C T := by
        apply Finset.disjoint_left.mpr
        exact fun i hi hit => (Finset.mem_sdiff.mp ((hB T hT).1 hit)).2 hi
      refine ⟨insert C B,?_,?_,?_⟩
      · intro T ht
        rcases Finset.mem_insert.mp ht with rfl|hm
        · exact ⟨hc,h⟩
        · exact ⟨(hB T hm).1.trans hs.1,(hB T hm).2⟩
      · intro U hu' V hv hne
        rcases Finset.mem_insert.mp hu' with rfl|hx <;> rcases Finset.mem_insert.mp hv with rfl|hy
        · exact (hne rfl).elim
        · exact hdj _ hy
        · exact (hdj _ hx).symm
        · exact hd hx hy hne
      · rw [Finset.biUnion_insert,hu]
        exact Finset.union_sdiff_of_subset hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hf]
      exact ⟨∅,by simp,by simp,by simp⟩

theorem circuit_score (C E : Edges r) :
    (∑ e ∈ C, ((1:ℤ) - 2 * if e ∈ E then (1:ℤ) else 0)) =
      (C.card:ℤ) - 2*(C ∩ E).card := by
  have he : C.filter (fun e => e ∈ E) = C ∩ E := by ext; simp
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,he]
  simp

theorem decomposition_score {x z : Bits r} (hz : z ≠ 0) (hk : D.mulVec z = 0)
    (hw : wt (x+z) ≤ wt x) :
    ∃ B : Finset (Edges r), B.Nonempty ∧ (∀ C ∈ B, Circuit D C) ∧
      (B : Set (Edges r)).PairwiseDisjoint (fun C => C) ∧ B.biUnion (fun C => C) = supp z ∧
      (∑ C ∈ B, ((C.card:ℤ) - 2*(C ∩ supp x).card)) ≤ 0 ∧
      ∃ C ∈ B, Heavy (supp x) C := by
  have he : EvenSet D (supp z) := by rw [EvenSet,ind_supp,hk]
  obtain ⟨B,hB,hd,hu⟩ := he.partition
  have hn : B.Nonempty := by
    by_contra! h
    simp [h] at hu
    exact (Finset.card_pos.mp (wt_pos hz)).ne_empty hu.symm
  have hs : (∑ C ∈ B, ((C.card:ℤ) - 2*(C ∩ supp x).card)) ≤ 0 := by
    simp_rw [← circuit_score]
    rw [← Finset.sum_biUnion hd,hu,circuit_score]
    have := wt_xor x z
    change (wt z:ℤ) - 2*(supp z ∩ supp x).card ≤ 0
    omega
  refine ⟨B,hn,fun C h => (hB C h).2,hd,hu,hs,?_⟩
  by_contra! h
  apply (not_lt_of_ge hs)
  apply Finset.sum_pos _ hn
  intro C hC
  have := h C hC
  unfold Heavy at this
  omega

end
end PaperMath.Graph
