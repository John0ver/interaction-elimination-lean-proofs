module

public import PaperMath.Common.LinearStageExecution
public import PaperMath.Appendix.AConfidence
public import PaperMath.Appendix.A1Matrix

/-! B.7 and the geometric step of E.6, final PDF pp. 24–25, 41–42.
All inequalities use the actual stage spaces of the given matrices. -/
@[expose] public section
namespace PaperMath.Observation
noncomputable section
open scoped Classical
open LinearStageExecution
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ}

theorem residual_le_tau {C : Set (ι → ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hs : Saturated C W) {x : ι → ZMod 2} (hx : x ∈ C) :
    tau 0 (W : Set (ι → ZMod 2)) ≤ tau x C := by
  have h := tau_translate 0 x (W : Set (ι → ZMod 2))
  rw [zero_add] at h
  rw [← h]
  apply tau_mono
  rintro _ ⟨v,hv,rfl⟩
  change v + x ∈ C
  rw [add_comm]
  exact hs x hx v hv

theorem residual_le_geometricF (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    tau 0 (orthogonal W : Set (ι → ZMod 2)) ≤ geometricF W := by
  let C := optimalCell W
  have hc : AdmissibleCell W C := (optimalCell_spec W).1
  have hpos : (0:ℝ) < C.toFinset.card := by
    exact_mod_cast (Set.toFinset_nonempty.mpr hc.1).card_pos
  have hmean : tau 0 (orthogonal W : Set (ι → ZMod 2)) ≤ meanCertificate C := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    calc
      _ = ∑ _x ∈ C.toFinset, tau 0 (orthogonal W : Set (ι → ZMod 2)) := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => residual_le_tau hc.2 (Set.mem_toFinset.mp hx)
  exact hmean.trans (le_add_of_nonneg_left (cellDeficit_nonneg hc.1))

theorem appendix_B7 (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    tau 0 (orthogonal W : Set (ι → ZMod 2)) ≤ geometricF W ∧
    geometricF W ≤ geometricG W ∧
    geometricG W ≤ (Module.finrank (ZMod 2) W : ℝ) + tau 0 (orthogonal W : Set (ι → ZMod 2)) :=
  ⟨residual_le_geometricF W, geometricF_le_geometricG W, geometricG_le le_rfl⟩

theorem stage_dim_total [Fintype κ] (S : Matrix κ ι (ZMod 2)) (stage : ι → Fin m) :
    (∑ j : Fin m, (Module.finrank (ZMod 2) (stageKnowledge (rowSpace S) stage j.val) : ℝ)) =
      (S.rank : ℝ) := by
  rw [← Nat.cast_sum, ← A1_dimension_sum S stage]
  exact congrArg Nat.cast (Fin.sum_univ_eq_sum_range
    (fun j => Module.finrank (ZMod 2) (stageKnowledge (rowSpace S) stage j)) m)

omit [Fintype ι] in
theorem stage_monotone (M : Matrix ρ ι (ZMod 2)) (S : Matrix κ ι (ZMod 2))
    (stage : ι → Fin m) (hS : rowSpace S ≤ rowSpace M) (j : ℕ) :
    stageKnowledge (rowSpace S) stage j ≤ stageKnowledge (rowSpace M) stage j :=
  Submodule.map_mono (inf_le_inf_right _ hS)

/-- E.6 after the communication and observation charges have been separated. -/
theorem workflowG_le_rank_residual [Fintype κ] (M : Matrix ρ ι (ZMod 2))
    (S : Matrix κ ι (ZMod 2)) (stage : ι → Fin m) (hS : rowSpace S ≤ rowSpace M) :
    workflowG M stage ≤ (S.rank : ℝ) + workflowTker S stage := by
  rw [← stage_dim_total S stage, workflowTker, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => geometricG_le (stage_monotone M S stage hS j.val)

theorem appendix_B7_sum [Fintype ρ] (M : Matrix ρ ι (ZMod 2)) (stage : ι → Fin m) :
    workflowTker M stage ≤ workflowPhi M stage ∧ workflowPhi M stage ≤ workflowG M stage ∧
    workflowG M stage ≤ (M.rank : ℝ) + workflowTker M stage :=
  ⟨Finset.sum_le_sum (fun _ _ => residual_le_geometricF _),
    Finset.sum_le_sum (fun _ _ => geometricF_le_geometricG _),
    workflowG_le_rank_residual M M stage le_rfl⟩

/-- Lifting an alternative preserves the expert's specified linear labels and
the earlier truths, with no condition on the later blocks. -/
theorem kernel_alternative (S : Matrix κ ι (ZMod 2)) (stage : ι → Fin m)
    (x : ι → ZMod 2) (j : Fin m) (v : {i // (stage i).val = j.val} → ZMod 2)
    (hv : v ∈ orthogonal (stageKnowledge (rowSpace S) stage j.val)) :
    ∃ y : ι → ZMod 2, S.mulVec x = S.mulVec y ∧
      (∀ i, (stage i).val < j.val → x i = y i) ∧
      (∀ i : {i // (stage i).val = j.val}, y i.val = x i.val + v i) := by
  rw [A1_kernel_projection] at hv
  obtain ⟨d,⟨hk,hpre⟩,rfl⟩ := hv
  refine ⟨x+d,?_,?_,fun i => rfl⟩
  · rw [Matrix.mulVec_add,show S.mulVec d = 0 from hk,add_zero]
  · intro i hi
    rw [Pi.add_apply,show d i = 0 from hpre i hi, add_zero]

end
end PaperMath.Observation
