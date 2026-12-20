module

public import PaperMath.Common.GraphPacking
public import PaperMath.Common.GraphPrune

/-! L.1. Restrict the parity obstruction to the vertices actually visited and retain the two extra vertices in the doubling estimate. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}
theorem Free.local_strict (hm : Multi D) {F : Edges r} (hf : Free D F)
    {U : Edges n} (hn : U.Nonempty) (hu : ∀ e ∈ F, supp (D.col e) ⊆ U) :
    F.card < U.card := by
  obtain ⟨u,hu'⟩ := hn
  let f : Edges r → Edges n := fun S => supp (D.mulVec (ind S))
  have hi : Set.InjOn f (F.powerset : Set (Edges r)) := by
    intro S hs T ht hst
    have he : D.mulVec (ind S) = D.mulVec (ind T) :=
      ResidualChecks.binarySupport_injective hst
    have ha : supp (ind S + ind T) ⊆ F := by
      apply (supp_add _ _).trans
      rw [supp_ind,supp_ind]
      exact Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht)
    exact ind_injective (add_eq_zero.mp (hf _ ha (by rw [Matrix.mulVec_add,he,add_self])))
  have hs : F.powerset.image f ⊂ U.powerset := by
    constructor
    · intro T hT
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
      apply Finset.mem_powerset.mpr
      apply (boundary_subset D (ind S)).trans
      rw [supp_ind]
      exact Finset.biUnion_subset.mpr fun e he => hu e (Finset.mem_powerset.mp hS he)
    intro h
    obtain ⟨S,_,he⟩ := Finset.mem_image.mp
      (h (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu')))
    have he' : D.mulVec (ind S) = point u :=
      ResidualChecks.binarySupport_injective (he.trans (supp_point u).symm)
    have hz := hm.total S
    rw [he',point_total] at hz
    exact one_ne_zero hz
  have h := Finset.card_lt_card hs
  rw [Finset.card_image_iff.mpr hi,Finset.card_powerset,Finset.card_powerset] at h
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

variable (D) (V : Finset (Fin n)) (E : Edges r) (a : Fin n)

theorem ball_growth (ha : a ∈ V) (hD : Incidence D) (hev : ∀ e ∈ E, supp (D.col e) ⊆ V)
    (hdeg : ∀ u ∈ V, 3 ≤ (inc D E u).card)
    (k : ℕ) (hshort : ∀ x, supp x ⊆ E → wt x ≤ 2*k+2 → D.mulVec x = 0 → x = 0) :
    2 * (ball D V E a k).card + 2 ≤ (ball D V E a (k+1)).card := by
  obtain ⟨hf,hp⟩ := ball_free D V E a hD hev k hshort
  let U := ball D V E a k
  have hi : inside D E U ⊆ touches D E U := by
    intro e he
    obtain ⟨h,hu⟩ := Finset.mem_filter.mp he
    obtain ⟨u,v,hj⟩ := hD e
    exact Finset.mem_filter.mpr ⟨h,u,hu (by simp [hj.ends]),(hj.mem _).2 (Or.inl rfl)⟩
  have hf' : Free D (inside D E U) := fun x hx => hf x (hx.trans hi)
  have hc : (inside D E U).card < U.card := hf'.local_strict hD.multi
    ⟨a,ball_center D V E a ha k⟩ (fun _ h => (Finset.mem_filter.mp h).2)
  have hd : 3*U.card ≤ (touches D E U).card + (inside D E U).card := by
    rw [← two_counts hD]
    have h := Finset.sum_le_sum (s := U) (fun u hu => hdeg u (Finset.mem_filter.mp hu).1)
    simpa [Nat.mul_comm] using h
  have hh : (touches D E U).card < (ball D V E a (k+1)).card :=
    hf.local_strict hD.multi ⟨a,ball_center D V E a ha (k+1)⟩ hp
  change 2*U.card + 2 ≤ _
  omega

theorem ball_count (ha : a ∈ V) (hD : Incidence D) (hev : ∀ e ∈ E, supp (D.col e) ⊆ V)
    (hdeg : ∀ u ∈ V, 3 ≤ (inc D E u).card)
    (s : ℕ) (hshort : ∀ x, supp x ⊆ E → wt x ≤ 2*s+2 → D.mulVec x = 0 → x = 0) :
    1 + 3*(2^s-1) ≤ (ball D V E a s).card := by
  have h (k : ℕ) (hk : k ≤ s) : 3*2^k ≤ (ball D V E a k).card + 2 := by
    induction k with
    | zero =>
      have hx := Finset.card_pos.mpr (show (ball D V E a 0).Nonempty from
        ⟨a, ball_center D V E a ha 0⟩)
      simpa using (show 3 ≤ (ball D V E a 0).card + 2 by omega)
    | succ k ih =>
      have hx := ball_growth D V E a ha hD hev hdeg k
        (fun x hx hw => hshort x hx (by omega))
      have hy := ih (by omega)
      rw [pow_succ]
      omega
  have hp : 0 < 2^s := by positivity
  have hh := h s le_rfl
  omega

end
end PaperMath.Graph
