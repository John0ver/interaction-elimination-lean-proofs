module

public import PaperMath.Common.GraphBallGrowth

/-! L.1. Exact deleted-edge and leftover counts, using the stated growth 1 + 3(2^s−1). -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
theorem short_cycle_at_depth (hD : Incidence D) {F : Edges r} (hd : 2*n < F.card) :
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
  have hn : 2 ≤ n := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    obtain ⟨u,v,hj⟩ := hD e
    have : u ≠ v := hj.1
    omega
  have h1 : 1+3*(2^s-1) ≤ n := (ball_count D V E a ha hD hev hdeg s
    (hshort s le_rfl)).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have h2 : n ≤ 2^s := Nat.le_pow_clog (by decide) _
  omega

/-- A maximal family leaves at most 2n edges, regardless of the
temporary vertex sets used to locate its members. -/
theorem leftover (hD : Incidence D) (F : Edges r) :
    ∃ B, Packing D F B ∧ (F \ B.biUnion id).card ≤ 2*n := by
  let U := Finset.univ.filter (Packing D F)
  have hem : ∅ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Packing]⟩
  obtain ⟨B,hB,hm⟩ := U.exists_max_image Finset.card ⟨∅,hem⟩
  obtain ⟨hb,hd⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B,⟨hb,hd⟩,?_⟩
  by_contra! h
  obtain ⟨S,hs,hc,hl⟩ := short_cycle_at_depth hD h
  have hdis (T) (hT : T ∈ B) : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact (Finset.mem_sdiff.mp (hs he)).2 (Finset.mem_biUnion.mpr ⟨T,hT,he'⟩)
  have hn : S ∉ B := by
    obtain ⟨e,he⟩ := hc.1
    exact fun h => Finset.disjoint_left.mp (hdis _ h) he he
  have hnew : insert S B ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | ht
      · exact ⟨hs.trans Finset.sdiff_subset,hc,hl⟩
      · exact hb T ht
    · intro T ht V hv hne
      rcases Finset.mem_insert.mp ht with rfl|ht' <;> rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact (hne rfl).elim
      · exact hdis _ hv'
      · exact (hdis _ ht').symm
      · exact hd ht' hv' hne
  have hx := hm _ hnew
  rw [Finset.card_insert_of_notMem hn] at hx
  omega

theorem packing_exact (hD : Incidence D) (hd : dense n r) :
    ∃ B, Packing D Finset.univ B ∧
      (Finset.univ \ B.biUnion id).card ≤ 2*n ∧
      r-2*n ≤ (B.biUnion id).card ∧ r ≤ 5*(B.biUnion id).card ∧
      (B.biUnion id).card ≤ d₀ n * B.card ∧ (r:ℝ)/(5*d₀ n) ≤ B.card := by
  obtain ⟨B,hB,h⟩ := leftover hD Finset.univ
  have hh := h
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hh
  have hu : (B.biUnion id).card ≤ d₀ n * B.card := by
    change (B.biUnion (fun S => S)).card ≤ _
    rw [Finset.card_biUnion hB.2]
    have hle := Finset.sum_le_sum (s := B) (fun S hS => (hB.1 _ hS).2.2)
    simpa [mul_comm] using hle
  unfold dense at hd
  refine ⟨B,hB,h,by omega,by omega,hu,?_⟩
  have hp : 0 < d₀ n := by unfold d₀; omega
  rw [div_le_iff₀ (by positivity),mul_comm]
  have hr : r ≤ 5*(B.biUnion id).card := by omega
  exact_mod_cast (show r ≤ 5*d₀ n*B.card by linarith only [hr,hu])

end
end PaperMath.Graph
