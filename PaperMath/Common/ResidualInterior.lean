module

public import PaperMath.Appendix.K1
public import PaperMath.Common.ExactCertificate

/-! Lemma K.1. The reduced certificate polytope in (K.9) has a strict interior point. -/
@[expose] public section
namespace PaperMath.ResidualChecks
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

variable (K : Set (ι → ZMod 2))

/-- The coordinates indexed by J in the discussion following (K.9). -/
def forced (i : ι) : Prop := Pi.single i (1 : ZMod 2) ∈ K

abbrev free := {i : ι // ¬ forced K i}

def extendFree (x : free K → ℝ) (i : ι) : ℝ :=
  if h : forced K i then 1 else x ⟨i,h⟩

theorem forced_weight {a : ι → ℝ} (ha : a ∈ cappedCertificateSet 0 K)
    {i : ι} (hi : forced K i) : a i = 1 := by
  have hd : differingCoordinates (0 : ι → ZMod 2) (Pi.single i 1) = {i} := by
    ext j
    by_cases h : j = i <;> simp [differingCoordinates,h,Pi.single_apply]
  refine le_antisymm (ha.2 i) ?_
  have hn : (Pi.single i 1 : ι → ZMod 2) ≠ 0 := by
    intro he
    simpa using congrFun he i
  simpa only [hd,Finset.sum_singleton] using ha.1.2 (Pi.single i 1) hi hn

theorem extend_restrict {a : ι → ℝ} (ha : a ∈ cappedCertificateSet 0 K) :
    extendFree K (fun i => a i.val) = a := by
  funext i
  by_cases h : forced K i
  · simpa [extendFree,h] using (forced_weight K ha h).symm
  · simp [extendFree,h]

theorem remaining_size {y : ι → ZMod 2} (hy : y ∈ K) (hn : y ≠ 0)
    (hf : ∀ i ∈ differingCoordinates 0 y, ¬ forced K i) :
    2 ≤ (differingCoordinates 0 y).card := by
  have hex : ∃ i, y i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨i,hi⟩ := hex
  have hm : i ∈ differingCoordinates 0 y := by simp [differingCoordinates,Ne.symm hi]
  by_contra! hb
  have hs : (differingCoordinates 0 y).card = 1 := by
    have := Finset.card_pos.mpr ⟨i,hm⟩
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hs
  rw [hj,Finset.mem_singleton] at hm
  subst j
  have he : y = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst j
      simpa using (binaryScalar_cases (y i)).resolve_left hi
    · have h0 : j ∉ differingCoordinates 0 y := by simp [hj,h]
      have hz : y j = 0 := by simpa [differingCoordinates,eq_comm] using h0
      simp [h,hz]
  exact hf i (by simp [hj]) (show Pi.single i (1:ZMod 2) ∈ K from he ▸ hy)

theorem strict_remaining {x : free K → ℝ} (hx : ∀ i, 1/2 < x i)
    {y : ι → ZMod 2} (hy : y ∈ K) (hn : y ≠ 0)
    (hf : ∀ i ∈ differingCoordinates 0 y, ¬ forced K i) :
    1 < ∑ i ∈ differingCoordinates 0 y, extendFree K x i := by
  have hc := remaining_size K hy hn hf
  have hd : (2 : ℝ) ≤ (differingCoordinates 0 y).card := by exact_mod_cast hc
  calc
    1 ≤ ∑ _i ∈ differingCoordinates 0 y, (1/2:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith
    _ < _ := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
      intro i hi
      simpa [extendFree,hf i hi] using hx ⟨i,hf i hi⟩

theorem open_box_feasible {x : free K → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (1/2:ℝ) 1) :
    extendFree K x ∈ cappedCertificateSet 0 K := by
  have hb (i : ι) : 0 ≤ extendFree K x i ∧ extendFree K x i ≤ 1 := by
    unfold extendFree
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · rename_i h
      obtain ⟨hl,hu⟩ := hx ⟨i,h⟩
      exact ⟨by linarith,hu.le⟩
  refine ⟨⟨fun i => (hb i).1,?_⟩,fun i => (hb i).2⟩
  intro y hy hn
  by_cases hf : ∀ i ∈ differingCoordinates 0 y, ¬ forced K i
  · exact (strict_remaining K (fun i => (hx i).1) hy hn hf).le
  · push Not at hf
    obtain ⟨i,hi,hh⟩ := hf
    have h := Finset.single_le_sum (f := extendFree K x) (fun j _ => (hb j).1) hi
    exact (show 1 ≤ extendFree K x i by simp [extendFree,hh]).trans h

/-- After deleting all forced coordinates, the constant 3/4 point is
interior in the whole coordinate space, including the zero-variable case. -/
theorem reduced_interior :
    (fun _ : free K => (3/4:ℝ)) ∈
      interior {x : free K → ℝ | extendFree K x ∈ cappedCertificateSet 0 K} := by
  let _ : Fintype (free K) := by unfold free; infer_instance
  let B := {x : free K → ℝ | ∀ i, x i ∈ Set.Ioo (1/2:ℝ) 1}
  have ho : IsOpen B := by
    simp only [B,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  exact mem_interior.mpr ⟨B,fun _ hx => open_box_feasible K hx,ho,fun _ => by norm_num⟩

end
end PaperMath.ResidualChecks
