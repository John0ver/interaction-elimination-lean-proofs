module

public import PaperMath.Common.GraphCore

/-! Breadth-first growth in L.1 via mod-two paths. For an edge touching the ball, the two paths to its endpoints plus the edge have zero boundary. Absence of short cycles makes their sum empty. This recovers each such edge from its two endpoints by one linear map. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

variable (D) (V : Finset (Fin n)) (E : Edges r) (a : Fin n)

def ball (k : ℕ) : Finset (Fin n) :=
  V.filter fun u => ∃ x, supp x ⊆ E ∧ wt x ≤ k ∧ D.mulVec x = point a + point u

theorem ball_center (ha : a ∈ V) (k : ℕ) : a ∈ ball D V E a k := by
  refine Finset.mem_filter.mpr ⟨ha,0,?_,?_,?_⟩
  · simp [supp,binarySupport]
  · simp [wt,supp,binarySupport]
  · rw [Matrix.mulVec_zero,add_self]

theorem ball_mono (k : ℕ) : ball D V E a k ⊆ ball D V E a (k+1) := by
  intro u hu
  obtain ⟨hh,x,hx,hk,he⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hh,x,hx,Nat.le_succ_of_le hk,he⟩

theorem two_steps (a u v : Fin n) :
    point a + point u + (point u + point v) = point a + point v := by
  rw [← add_assoc,add_assoc (point a),add_self,add_zero]

theorem next_vertex (hev : ∀ e ∈ E, supp (D.col e) ⊆ V)
    {u v : Fin n} {e : Fin r} {k : ℕ} (he : e ∈ E) (hj : Joins D e u v)
    (hu : u ∈ ball D V E a k) : v ∈ ball D V E a (k+1) := by
  obtain ⟨_,x,hx,hk,heq⟩ := Finset.mem_filter.mp hu
  have hv : v ∈ V := hev e he (by simp [hj.ends])
  refine Finset.mem_filter.mpr ⟨hv,x+point e,(supp_add _ _).trans ?_,?_,?_⟩
  · rw [supp_point]
    exact Finset.union_subset hx (Finset.singleton_subset_iff.mpr he)
  · exact (wt_add _ _).trans (by rw [wt_point]; omega)
  · rw [Matrix.mulVec_add,heq,show D.mulVec (point e) = D.col e from D.mulVec_single_one e,
      hj.2,two_steps]

theorem ball_lifts (k : ℕ) :
    ∃ P : Mat r n, ∀ v,
      (v ∈ ball D V E a k → wt (P.col v) ≤ k) ∧
      (v ∈ ball D V E a (k+1) → supp (P.col v) ⊆ E ∧ wt (P.col v) ≤ k+1 ∧
        D.mulVec (P.col v) = point a + point v) := by
  have hex (v : Fin n) : ∃ x : Bits r,
      (v ∈ ball D V E a k → wt x ≤ k) ∧
      (v ∈ ball D V E a (k+1) → supp x ⊆ E ∧ wt x ≤ k+1 ∧
        D.mulVec x = point a + point v) := by
    by_cases h : v ∈ ball D V E a k
    · obtain ⟨x,hs,hw,he⟩ := (Finset.mem_filter.mp h).2
      exact ⟨x,fun _ => hw,fun _ => ⟨hs,Nat.le_succ_of_le hw,he⟩⟩
    by_cases h' : v ∈ ball D V E a (k+1)
    · obtain ⟨x,hx⟩ := (Finset.mem_filter.mp h').2
      exact ⟨x,fun hv => (h hv).elim,fun _ => hx⟩
    exact ⟨0,fun hv => (h hv).elim,fun hv => (h' hv).elim⟩
  choose f hf using hex
  exact ⟨Matrix.of fun e v => f v e,hf⟩

theorem ball_free (hD : Incidence D) (hev : ∀ e ∈ E, supp (D.col e) ⊆ V)
    (k : ℕ) (hshort : ∀ x, supp x ⊆ E → wt x ≤ 2*k+2 → D.mulVec x = 0 → x = 0) :
    Free D (touches D E (ball D V E a k)) ∧
    ∀ e ∈ touches D E (ball D V E a k), supp (D.col e) ⊆ ball D V E a (k+1) := by
  obtain ⟨P,hP⟩ := ball_lifts D V E a k
  have hpair (e) (h : e ∈ touches D E (ball D V E a k)) :
      ∃ u v, Joins D e u v ∧ u ∈ ball D V E a k ∧ v ∈ ball D V E a (k+1) := by
    obtain ⟨he,u,hu,hu'⟩ := Finset.mem_filter.mp h
    obtain ⟨v,hj⟩ := hD.other e hu'
    exact ⟨u,v,hj,hu,next_vertex D V E a hev he hj hu⟩
  constructor
  · apply free_of_left_inverse P
    intro e he
    obtain ⟨u,v,hj,hu,hv⟩ := hpair e he
    obtain ⟨hsu,_,hdu⟩ := (hP u).2 (ball_mono D V E a k hu)
    obtain ⟨hsv,hwv,hdv⟩ := (hP v).2 hv
    have hwu := (hP u).1 hu
    rw [hj.2,Matrix.mulVec_add,show P.mulVec (point u) = P.col u from P.mulVec_single_one u,
      show P.mulVec (point v) = P.col v from P.mulVec_single_one v]
    apply add_eq_zero.mp
    apply hshort
    · refine (supp_add _ _).trans (Finset.union_subset
        ((supp_add _ _).trans (Finset.union_subset hsu hsv)) ?_)
      rw [supp_point,Finset.singleton_subset_iff]
      exact (Finset.mem_filter.mp he).1
    · have h1 := wt_add (P.col u) (P.col v)
      have h2 := wt_add (P.col u + P.col v) (point e)
      rw [wt_point] at h2
      omega
    · rw [Matrix.mulVec_add,Matrix.mulVec_add,hdu,hdv,
        show D.mulVec (point e) = D.col e from D.mulVec_single_one e,hj.2,
        add_comm (point a) (point u),two_steps,add_self]
  · intro e he
    obtain ⟨u,v,hj,hu,hv⟩ := hpair e he
    rw [hj.ends,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨ball_mono D V E a k hu,hv⟩

theorem double_ball (hD : Incidence D) (hev : ∀ e ∈ E, supp (D.col e) ⊆ V)
    (hdeg : ∀ u ∈ V, 3 ≤ (inc D E u).card)
    (k : ℕ) (hshort : ∀ x, supp x ⊆ E → wt x ≤ 2*k+2 → D.mulVec x = 0 → x = 0) :
    2 * (ball D V E a k).card ≤ (ball D V E a (k+1)).card := by
  obtain ⟨hf,hp⟩ := ball_free D V E a hD hev k hshort
  let U := ball D V E a k
  have hi : inside D E U ⊆ touches D E U := by
    intro e he
    obtain ⟨h,hu⟩ := Finset.mem_filter.mp he
    obtain ⟨u,v,hj⟩ := hD e
    exact Finset.mem_filter.mpr ⟨h,u,hu (by simp [hj.ends]),(hj.mem _).2 (Or.inl rfl)⟩
  have hf' : Free D (inside D E U) := fun x hx => hf x (hx.trans hi)
  have hc : (inside D E U).card ≤ U.card := hf'.card (fun _ h => (Finset.mem_filter.mp h).2)
  have hd : 3*U.card ≤ (touches D E U).card + (inside D E U).card := by
    rw [← two_counts hD]
    have h := Finset.sum_le_sum (s := U) (fun u hu => hdeg u (Finset.mem_filter.mp hu).1)
    simpa [Nat.mul_comm] using h
  have hh : (touches D E U).card ≤ (ball D V E a (k+1)).card := hf.card hp
  change 2*U.card ≤ _
  omega

end
end PaperMath.Graph
