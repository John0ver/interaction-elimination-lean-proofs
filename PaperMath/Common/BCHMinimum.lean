module

public import PaperMath.Common.BCHSeparation

/-! I.4. Take the minimum over the nonzero kernel, and use the
actual minimum in the uniform certificate. -/
@[expose] public section
namespace PaperMath.BCH.Code
noncomputable section
open Masked
open scoped Classical
variable {r : ℕ} (C : Code r)

def Minimum (d : ℕ) : Prop :=
  (∃ x ∈ LinearMap.ker C.H.mulVecLin, x ≠ 0 ∧ (binarySupport x).card = d) ∧
  ∀ x ∈ LinearMap.ker C.H.mulVecLin, x ≠ 0 → d ≤ (binarySupport x).card

theorem minimum_exists (hr : 256 ≤ r) : ∃ d, C.Minimum d := by
  have hh := (C.appendix_F32 hr).2
  have he : ∃ x ∈ LinearMap.ker C.H.mulVecLin, x ≠ 0 := by
    by_contra! hn
    have hk : LinearMap.ker C.H.mulVecLin = ⊥ :=
      eq_bot_iff.mpr (fun x hx => hn x hx)
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
    simp at h
    omega
  have hn : ∃ d, ∃ x ∈ LinearMap.ker C.H.mulVecLin,
      x ≠ 0 ∧ (binarySupport x).card = d := by
    obtain ⟨x,hx,hz⟩ := he
    exact ⟨_,x,hx,hz,rfl⟩
  exact ⟨Nat.find hn,Nat.find_spec hn,fun x hx hz =>
    Nat.find_min' hn ⟨x,hx,hz,rfl⟩⟩

variable {C} {d : ℕ}

theorem Minimum.bound (hd : C.Minimum d) : distance r ≤ d := by
  obtain ⟨x,hx,hz,rfl⟩ := hd.1
  rw [← orthogonal_rowSpace] at hx
  exact C.space.2.1 x hx hz

theorem Minimum.pos (hd : C.Minimum d) : 0 < d :=
  (show 0 < distance r by unfold distance; omega).trans_le hd.bound

theorem Minimum.certificate (hd : C.Minimum d) :
    IsCertificate 0 (orthogonal (rowSpace C.H) : Set (Fin r → ZMod 2))
      (fun _ => (1:ℝ)/d) := by
  rw [orthogonal_rowSpace]
  refine ⟨fun _ => by positivity,?_⟩
  intro x hx hn
  have he : differingCoordinates 0 x = binarySupport x := by
    ext i
    simp [differingCoordinates,binarySupport,ne_comm]
  rw [he,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hd.pos)).mpr (by
    rw [one_mul]; exact_mod_cast hd.2 x hx hn)

theorem Minimum.mass_bound (hd : C.Minimum d) : Masked.residual C.H ≤ (r:ℝ)/d := by
  simpa [Masked.residual,certificateMass,div_eq_mul_inv] using tau_le_certificate hd.certificate

theorem Minimum.cost (hd : C.Minimum d) (hr : 1 ≤ r) :
    (C.h:ℝ) + (r:ℝ)/d ≤ 4 * residualScale r := by
  apply le_trans _ (C.cost hr)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (show 0 < distance r by unfold distance; omega)) (Nat.cast_le.mpr hd.bound))

theorem appendix_I4 (C : Code r) (hr : 256 ≤ r) :
    ∃ d, C.Minimum d ∧ (C.h:ℝ) ≤ 4 * residualScale r ∧
      separation r / 4 ≤ (d:ℝ) ∧ Masked.residual C.H ≤ (r:ℝ)/d := by
  obtain ⟨d,hd⟩ := C.minimum_exists hr
  have hr1 : 1 ≤ r := by omega
  have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr1
  have hl := zero_lt_one.trans_le (one_le_logb_two_succ hr1)
  have hs : 0 < residualScale r := by unfold residualScale; positivity
  have hu := (div_le_iff₀ (Nat.cast_pos.mpr hd.pos)).mp
    ((le_add_of_nonneg_left (Nat.cast_nonneg C.h)).trans (hd.cost hr1))
  refine ⟨d,hd,(C.appendix_F32 hr).1,?_,hd.mass_bound⟩
  apply (mul_le_mul_iff_left₀ hs).mp
  linarith only [hu,separation_product hr1]

end
end PaperMath.BCH.Code
