module

public import PaperMath.Common.GraphEdges
public import PaperMath.Common.RankLesson

/-! L.2–L.3. Apply the explicit odd power checks to the boundary vector, then retain only an independent basis of rows. The minimum distance is a property of the composed edge matrix. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

variable {g h : ℕ}

def Distance (H : Mat h r) (g : ℕ) :=
  ∀ x, x ≠ 0 → H.mulVec x = 0 → g ≤ wt x

theorem Distance.certificate {H : Mat h r} (hs : Distance H g) (hg : 1 ≤ g)
    (s : Bits h) {x : Bits r} (hx : x ∈ Correction.cell H s) :
    IsCertificate x (Correction.cell H s) (fun _ => 1/(g:ℝ)) := by
  have hg0 : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  refine ⟨fun _ => by positivity,?_⟩
  intro y hy hn
  have hw := hs (x-y) (sub_ne_zero.mpr (Ne.symm hn))
    (by rw [Matrix.mulVec_sub,show H.mulVec x = s from hx,show H.mulVec y = s from hy,sub_self])
  unfold wt supp at hw
  rw [Correction.sub_support] at hw
  rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,le_div_iff₀ hg0,one_mul]
  exact_mod_cast hw

theorem Distance.upper {H : Mat h r} (hs : Distance H g) (hg : 1 ≤ g) :
    mass H ≤ (r:ℝ) / g := by
  have hC : IsCertificate 0 (LinearMap.ker H.mulVecLin : Set (Bits r))
      (fun _ => 1/(g:ℝ)) :=
    hs.certificate hg 0 (x := 0) (by change H.mulVec 0 = 0; simp)
  simpa [mass,certificateMass,div_eq_mul_inv] using tau_le_certificate hC

theorem Girth.distance (h : Girth D g) : Distance D g :=
  fun _ hx hk => h.lower hx hk

theorem NoBridge.unknown (hb : NoBridge D) (x : Bits r) (e : Fin r) :
    ∃ y, D.mulVec y = D.mulVec x ∧ y e ≠ x e := by
  obtain ⟨z,hz,he⟩ := hb e
  refine ⟨x+z,by rw [Matrix.mulVec_add,hz,add_zero],?_⟩
  intro h
  exact he (add_left_cancel (h.trans (add_zero (x e)).symm))

theorem row_le_of_kernel {H : Mat h r}
    (h : ∀ x, D.mulVec x = 0 → H.mulVec x = 0) : rowSpace H ≤ rowSpace D := by
  rw [← orthogonal_orthogonal (rowSpace D)]
  intro u hu v hv
  rw [orthogonal_rowSpace] at hv
  have hh : v ∈ orthogonal (rowSpace H) := by rw [orthogonal_rowSpace]; exact h v hv
  change dotProduct v u = 0
  rw [dotProduct_comm]
  exact hh u hu

theorem kernel_of_rows {H : Mat h r} (hle : rowSpace H ≤ rowSpace D)
    (x : Bits r) (hx : D.mulVec x = 0) : H.mulVec x = 0 := by
  have hv : x ∈ orthogonal (rowSpace D) := by rw [orthogonal_rowSpace]; exact hx
  have hw : x ∈ orthogonal (rowSpace H) := fun u hu => hv u (hle hu)
  rw [orthogonal_rowSpace] at hw
  exact hw

theorem boundary_distance (hD : Incidence D) (hG : Girth D g)
    (B : Complete.PowerRows n (g-1)) : Distance (B.H * D) g := by
  intro x hx h
  rw [← Matrix.mulVec_mulVec] at h
  by_cases hy : D.mulVec x = 0
  · exact hG.lower hx hy
  · have h1 : 2*(g-1)+1 ≤ wt (D.mulVec x) := B.separated _ hy h
    have h2 := boundary_weight hD x
    omega

structure Boundary (D : Mat n r) (g : ℕ) where
  bits : ℕ
  H : Mat bits r
  independent : LinearIndependent (ZMod 2) H.row
  full : H.rank = bits
  legal : rowSpace H ≤ rowSpace D
  size : bits ≤ (g-1)*BCH.ell n
  distance : Distance H g

theorem boundary_basis (hD : Incidence D) (hG : Girth D g) :
    ∃ (B : Complete.PowerRows n (g-1)) (P : Boundary D g),
      rowSpace P.H = rowSpace (B.H * D) := by
  obtain ⟨S,hS,_⟩ := hG.2
  obtain ⟨e,_⟩ := hS.1
  obtain ⟨v,_⟩ := hD e
  obtain ⟨B⟩ := Complete.power_rows (show 1 ≤ n from Nat.zero_lt_of_lt v.isLt) (g-1)
  let A := B.H * D
  obtain ⟨H,hi,hl,hr⟩ := exists_independent_row_matrix (rowSpace A)
  have hx : rowSpace A ≤ rowSpace D := row_le_of_kernel (by
    intro x h; rw [show A = B.H * D from rfl,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero])
  have hs : Module.finrank (ZMod 2) (rowSpace A) ≤ (g-1) * BCH.ell n :=
    A.rank_eq_finrank_span_row.symm.le.trans
      (A.rank_le_card_height.trans ((Fintype.card_fin _).le.trans B.length_le))
  have hd : Distance H g := fun x hx' hk => boundary_distance hD hG B x hx'
    (kernel_of_rows hl.ge x hk)
  exact ⟨B,⟨_,H,hi,hr,hl.le.trans hx,hs,hd⟩,hl⟩

theorem Boundary.factor (P : Boundary D g) : ∃ C : Mat P.bits n, P.H = C * D := by
  obtain ⟨E,hE⟩ := RankLesson.convert_rows D P.H P.legal
  refine ⟨LinearMap.toMatrix' E,Matrix.mulVec_injective ?_⟩
  funext x
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,hE]

end
end PaperMath.Graph
