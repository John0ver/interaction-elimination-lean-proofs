module

public import PaperMath.Common.GraphTrail

/-! L.29. A nonzero kernel ambiguity has an offending simple circuit. The induction removes a whole circuit at each step and works for disconnected supports. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def Heavy (E F : Edges r) : Prop := F.card ≤ 2*(F ∩ E).card
def Ambiguous (D : Mat n r) (x : Bits r) : Prop :=
  ∃ z : Bits r, z ≠ 0 ∧ D.mulVec z = 0 ∧ wt (x+z) ≤ wt x

theorem supp_xor (x z : Bits r) :
    supp (x+z) = (supp x \ supp z) ∪ (supp z \ supp x) := by
  ext i
  rcases ResidualChecks.binaryScalar_cases (x i) with h|h <;>
    rcases ResidualChecks.binaryScalar_cases (z i) with t|t <;>
    simp [h,t,CharTwo.add_self_eq_zero]

theorem wt_xor (x z : Bits r) :
    wt (x+z) + 2*(supp z ∩ supp x).card = wt x + wt z := by
  have hd : Disjoint (supp x \ supp z) (supp z \ supp x) := by
    exact Finset.disjoint_left.mpr fun _ h t => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp t).1
  have hx := Finset.card_sdiff_add_card_inter (supp x) (supp z)
  have hz := Finset.card_sdiff_add_card_inter (supp z) (supp x)
  rw [Finset.inter_comm] at hx
  rw [wt,supp_xor,Finset.card_union_of_disjoint hd]
  unfold wt
  omega

theorem heavy_circuit {F E : Edges r} (hF : EvenSet D F) (hn : F.Nonempty)
    (hh : Heavy E F) : ∃ C ⊆ F, Circuit D C ∧ Heavy E C := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain ⟨C,hc,h⟩ := even_subset hn hF
    by_cases hm : Heavy E C
    · exact ⟨C,hc,h,hm⟩
    have hs : F \ C ⊂ F := by
      obtain ⟨a,ha⟩ := h.1
      exact ⟨Finset.sdiff_subset,fun ht => (Finset.mem_sdiff.mp (ht (hc ha))).2 ha⟩
    have hx : (F \ C) ∩ E = (F ∩ E) \ (C ∩ E) := by
      ext i
      simp
      grind
    have hu : C ∩ E ⊆ F ∩ E := Finset.inter_subset_inter hc le_rfl
    have hf := Finset.card_sdiff_add_card_eq_card hc
    have he := Finset.card_sdiff_add_card_eq_card hu
    rw [← hx] at he
    have hp : (F \ C).card < 2*((F \ C) ∩ E).card := by
      unfold Heavy at hh hm
      omega
    have hne : (F \ C).Nonempty := by
      by_contra! ht
      rw [ht] at hp
      simp at hp
    obtain ⟨S,ht,hs',hm'⟩ := ih _ hs (hF.diff h.2.1 hc) hne hp.le
    exact ⟨S,ht.trans Finset.sdiff_subset,hs',hm'⟩

theorem Ambiguous.offending {x : Bits r} (ha : Ambiguous D x) :
    ∃ C, Circuit D C ∧ Heavy (supp x) C := by
  obtain ⟨z,hz,hk,hw⟩ := ha
  have hh : Heavy (supp x) (supp z) := by
    change wt z ≤ _
    have := wt_xor x z
    omega
  have he : EvenSet D (supp z) := by rw [EvenSet,ind_supp,hk]
  obtain ⟨C,_,hc,hh'⟩ := heavy_circuit he (Finset.card_pos.mp (wt_pos hz)) hh
  exact ⟨C,hc,hh'⟩

end
end PaperMath.Graph
