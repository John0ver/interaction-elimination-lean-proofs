module

public import PaperMath.Common.CorrectionLesson

/-! Lemma J.1, mathematical execution and accounting. The fee includes the
fixed full-row-rank label, every reached verification and the reached fallback. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open C2
variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {δ w γ : ℝ} {h t : ℕ}

theorem corrected_test {H : Matrix (Fin h) ι (ZMod 2)} (hr : H.rank = h)
    (hs : Separated H t) (s : Word (Fin h)) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (hR : 16 ≤ Fintype.card ι) (ht : 1 ≤ t) (hu : 2*t ≤ Fintype.card ι)
    (hd : 0 < δ) (he : δ ≤ 1/8) :
    ∃ E : Test ι, Realized H t s p δ E ∧
      (∀ u, (E.calls u : ℝ) ≤ hardCap (Fintype.card ι) (Real.log (1/δ))) ∧
      ∀ x ∈ cell H s, E.error x ≤ δ ∧ E.mean x ≤ charge (Fintype.card ι) t (Real.log (1/δ)) := by
  let R := Fintype.card ι
  have hL := (confidence hd he).1.trans (confidence hd he).2.1
  by_cases hsub : (cell H s).Subsingleton
  · obtain ⟨z,hz⟩ := label_nonempty H hr s
    exact ⟨immediate z,exact_test s (fun _ hx => hsub hz hx) hd.le
      (charge_nonneg hR ht hu (le_trans (by norm_num) hL)) (hardCap_nonneg hR hL)⟩
  have hH := (appendix_J6 hd he).1
  have hT : 1 ≤ (R:ℝ) / ((2*t+1:ℕ):ℝ) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast nontrivial_width hs s hsub)
  have htr : (R:ℝ) / ((2*t+1:ℕ):ℝ) ≤ R :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ 2*t+1 by omega))
  obtain ⟨F⟩ := exists_verifierFamily _ hsub p hp _ hH
  refine ⟨fresh H t s hp F,Or.inr ⟨hp,F,rfl⟩,?_,?_⟩
  · intro u
    have hT0 := zero_le_one.trans hT
    exact (appendix_J8 (propose H t s) F (uniform_tau hs s) hT0 hR ht hu hd he u).trans
      (sharp_le hR ht hT0 htr hL)
  · intro x hx
    have hn := appendix_J5 ht hu
    have h := run_bounds (propose H t s) (J := retries R) F hp hH hT (uniform_tau hs s)
      x hx (proposal_mass hs s hp hn.1 ht hn.2.2.1 hx) (fallback_bound hR hd he).1
    exact ⟨h.1.trans (total_error hR hd he),h.2.trans (expected_bound hR ht hu hd he)⟩

theorem appendix_J1 {H : Matrix (Fin h) ι (ZMod 2)} (hr : H.rank = h)
    (hs : Separated H t) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (hR : 16 ≤ Fintype.card ι) (ht : 1 ≤ t) (hu : 2*t ≤ Fintype.card ι)
    (hd : 0 < δ) (he : δ ≤ 1/8) (hw : 0 ≤ w) (γ : ℝ) :
    ∃ P : Lesson ι p δ, P.bits = h ∧ HEq P.H H ∧ P.radius = t ∧
      P.Reliable ∧ P.Capped (hardCap (Fintype.card ι) (Real.log (1/δ))) ∧
      P.Bounded w γ (γ * h + w * charge (Fintype.card ι) t (Real.log (1/δ))) := by
  choose E hE hcap hperf using fun s => corrected_test hr hs s hp hR ht hu hd he
  let P : Lesson ι p δ := ⟨h,H,hr,t,E,hE⟩
  have hx (x : Word ι) : x ∈ cell H (H.mulVec x) := rfl
  exact ⟨P,rfl,HEq.rfl,rfl,fun x => (hperf _ x (hx x)).1,hcap,
    fun x => add_le_add le_rfl (mul_le_mul_of_nonneg_left (hperf _ x (hx x)).2 hw)⟩

end
end PaperMath.Correction
