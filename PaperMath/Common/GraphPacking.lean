module

public import PaperMath.Common.GraphBalls

/-! Short cycles and their edge-disjoint packing, L.1. Only the cycle is removed from the original edge set. The minimum-degree subgraph is rebuilt at every induction step. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

theorem short_cycle (hD : Incidence D) {F : Edges r} (hd : 2*n < F.card) :
    ∃ S ⊆ F, Circuit D S ∧ S.card ≤ d₀ n := by
  obtain ⟨V,E,⟨a,ha⟩,hef,hev,hdeg⟩ := core hD hd
  by_contra h
  let s := Nat.clog 2 n
  have hshort (k : ℕ) (hk : k ≤ s) (x : Bits r) (hx : supp x ⊆ E)
      (hw : wt x ≤ 2*k+2) (hz : D.mulVec x = 0) : x = 0 := by
    by_contra hn
    obtain ⟨S,hS,hc⟩ := even_subset (D := D) (Finset.card_pos.mp (wt_pos hn))
      (by rw [EvenSet,ind_supp,hz])
    have hs : S.card ≤ wt x := Finset.card_le_card hS
    apply h
    exact ⟨S,(hS.trans hx).trans hef,hc,hs.trans (hw.trans (show 2*k+2 ≤ 2*s+2 by omega))⟩
  have growth (k : ℕ) (hk : k ≤ s+1) : 2^k ≤ (ball D V E a k).card := by
    induction k with
    | zero => exact Finset.card_pos.mpr ⟨a,ball_center D V E a ha 0⟩
    | succ k ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans
        (double_ball D V E a hD hev hdeg k (hshort k (by omega)))
  have h1 : 2^(s+1) ≤ n := (growth (s+1) le_rfl).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have h2 : n ≤ 2^s := Nat.le_pow_clog (by decide) _
  have h3 : 0 < 2^s := by positivity
  rw [pow_succ] at h1
  omega

def Packing (D : Mat n r) (F : Edges r) (B : Finset (Edges r)) :=
  (∀ S ∈ B, S ⊆ F ∧ Circuit D S ∧ S.card ≤ d₀ n) ∧
  (B : Set (Edges r)).PairwiseDisjoint (fun S => S)

theorem short_packing (hD : Incidence D) (F : Edges r) :
    ∃ B, Packing D F B ∧ F.card ≤ 2*n + d₀ n * B.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hd : F.card ≤ 2*n
    · exact ⟨∅,⟨by simp,by simp⟩,by simpa⟩
    obtain ⟨S,hs,hc,hl⟩ := short_cycle hD (lt_of_not_ge hd)
    have hss : F \ S ⊂ F := by
      refine ⟨Finset.sdiff_subset,?_⟩
      obtain ⟨e,he⟩ := hc.1
      exact fun h => (Finset.mem_sdiff.mp (h (hs he))).2 he
    obtain ⟨B,⟨hB,hdis⟩,hb⟩ := ih _ hss
    have hdj (T) (hT : T ∈ B) : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      exact fun i hi hit => (Finset.mem_sdiff.mp ((hB T hT).1 hit)).2 hi
    have hn : S ∉ B := by
      obtain ⟨e,he⟩ := hc.1
      exact fun h => Finset.disjoint_left.mp (hdj S h) he he
    refine ⟨insert S B,⟨?_,?_⟩,?_⟩
    · intro T ht
      rcases Finset.mem_insert.mp ht with rfl|h
      · exact ⟨hs,hc,hl⟩
      · exact ⟨(hB T h).1.trans hss.1,(hB T h).2⟩
    · intro U hu V hv hne
      rcases Finset.mem_insert.mp hu with rfl|hu' <;> rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact (hne rfl).elim
      · exact hdj _ hv'
      · exact (hdj _ hu').symm
      · exact hdis hu' hv' hne
    · rw [Finset.card_insert_of_notMem hn,Nat.mul_add,Nat.mul_one]
      rw [Finset.card_sdiff_of_subset hs] at hb
      omega

theorem packing_mass {a : Fin r → ℝ}
    (ha : IsCertificate 0 (LinearMap.ker D.mulVecLin : Set (Bits r)) a)
    {F : Edges r} {B : Finset (Edges r)} (h : Packing D F B) :
    (B.card:ℝ) ≤ certificateMass a := by
  have h1 (S) (hs : S ∈ B) : (1:ℝ) ≤ ∑ e ∈ S, a e := by
    obtain ⟨_,hc,_⟩ := h.1 S hs
    have hd : differingCoordinates 0 (ind S) = S := by
      ext i
      simp [differingCoordinates,ind,PowerLocator.supportWord]
    simpa only [hd] using ha.2 (ind S) hc.2.1 (ind_ne hc.1)
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_biUnion h.2] at h2
  exact h2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ha.1 i))

theorem mass_lower (hD : Incidence D) (hd : dense n r) : (r:ℝ)/(5*d₀ n) ≤ mass D := by
  obtain ⟨B,hB,h⟩ := short_packing hD Finset.univ
  have hh := packing_mass (optimalCertificate_spec _ _).1 hB
  rw [Finset.card_univ,Fintype.card_fin] at h
  unfold dense at hd
  have hn : r ≤ 5*d₀ n*B.card := by linarith
  have hp : 0 < d₀ n := by unfold d₀; omega
  apply le_trans _ hh
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hn

theorem girth_upper {g : ℕ} (hD : Incidence D) (h : Girth D g) (hd : dense n r) :
    g ≤ d₀ n := by
  obtain ⟨S,hS,_⟩ := h.2
  have hr := (Finset.card_pos.mpr hS.1).trans_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have h1 : 2*n < (Finset.univ : Edges r).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    unfold dense at hd
    omega
  obtain ⟨T,_,hc,ht⟩ := short_cycle hD h1
  exact (h.1 T hc).trans ht

end
end PaperMath.Graph
