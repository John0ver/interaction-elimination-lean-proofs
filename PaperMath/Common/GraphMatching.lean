module

public import PaperMath.Common.GraphStubs

/-! L.5. Exact count for a set of disjoint prescribed pairs. Swapping two available partners is a bijection preserving the already prescribed pairs. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {ι : Type} {A : ι × Bool → Stub n} {I : Finset ι} {a b c : Stub n}

theorem partner_le (hb : b ∈ pool A I a) (hc : c ∈ pool A I a) :
    ((matchesOn A I).filter (fun ω => mate ω a = b)).card ≤
    ((matchesOn A I).filter (fun ω => mate ω a = c)).card := by
  obtain ⟨hb1,hb2⟩ := mem_pool.mp hb
  obtain ⟨hc1,hc2⟩ := mem_pool.mp hc
  let σ := Equiv.swap b c
  have hs (x : Stub n) (hx : x ∈ used A I) : σ x = x := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun h => hb2 (h ▸ hx)
    · exact fun h => hc2 (h ▸ hx)
  have ha : σ a = a := Equiv.swap_apply_of_ne_of_ne hb1.symm hc1.symm
  apply Finset.card_le_card_of_injOn (fun ω : Sample n => ω.trans σ)
  · intro ω hω
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hω
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_matches.mpr
      intro i hi
      have h := mate_trans ω σ (A (i,false))
      rw [hs _ (used_mem hi _),mem_matches.mp hm i hi,hs _ (used_mem hi _)] at h
      exact h
    · have h := mate_trans ω σ a
      rw [ha,he] at h
      exact h.trans (Equiv.swap_apply_left _ _)
  · intro ω _ τ _ he
    apply Equiv.ext
    intro d
    exact σ.injective (DFunLike.congr_fun he d)

theorem matching_step [DecidableEq ι] (ha : Function.Injective A) {i : ι} (hi : i ∉ I) :
    (matchesOn A I).card = (8*n-2*I.card-1) * (matchesOn A (insert i I)).card := by
  let u := A (i,false)
  let v := A (i,true)
  have hu : u ∉ used A I := used_fresh ha hi _
  have hv : v ∈ pool A I u := mem_pool.mpr
    ⟨(fun h => by have h' : (i,true) = (i,false) := ha h; cases h'),used_fresh ha hi _⟩
  have hm : ((matchesOn A I).filter (fun ω => mate ω u = v)) = matchesOn A (insert i I) := by
    ext ω
    simp [u,v,and_comm]
  have hp : Set.MapsTo (fun ω => mate ω u) (matchesOn A I : Set (Sample n))
      (pool A I u : Set (Stub n)) := fun _ h => mate_free h hu
  calc
    _ = ∑ c ∈ pool A I u, ((matchesOn A I).filter (fun ω => mate ω u = c)).card :=
      Finset.card_eq_sum_card_fiberwise hp
    _ = (pool A I u).card * (matchesOn A (insert i I)).card := by
      apply Finset.sum_const_nat
      intro c hc
      rw [← hm]
      exact le_antisymm (partner_le hc hv) (partner_le hv hc)
    _ = _ := by rw [pool_card ha hu]

def pairDenom (n j : ℕ) : ℕ := ∏ k ∈ Finset.range j, (8*n-2*k-1)

theorem matching_count (ha : Function.Injective A) (I : Finset ι) :
    pairDenom n I.card * (matchesOn A I).card = Fintype.card (Sample n) := by
  induction I using Finset.induction_on with
  | empty => simp [pairDenom,matchesOn]
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,pairDenom,Finset.prod_range_succ,Nat.mul_assoc,
      ← matching_step ha hi]
    exact ih

theorem pairDenom_lower {j : ℕ} (hj : 2*j ≤ n) : (4*n)^j ≤ pairDenom n j := by
  calc
    _ = ∏ _k ∈ Finset.range j, (4*n) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (s := Finset.range j)
      intro k hk
      have := Finset.mem_range.mp hk
      omega

theorem matching_bound (ha : Function.Injective A) (I : Finset ι) (hi : 2*I.card ≤ n) :
    (4*n)^I.card * (matchesOn A I).card ≤ Fintype.card (Sample n) :=
  (Nat.mul_le_mul_right _ (pairDenom_lower hi)).trans_eq (matching_count ha I)

end
end PaperMath.Graph
