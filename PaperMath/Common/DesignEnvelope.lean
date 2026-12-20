module

public import PaperMath.Common.DesignEquivalence
public import PaperMath.Appendix.CoordinatePropositions
public import PaperMath.Appendix.A3
public import PaperMath.Common.FixedParameters

/-! N.3. Sum the sharp rank envelope over the ordered partition. A bounded missing-rank budget controls the loss with respect to complete expertise. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees FixedLesson
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

def completeSum (s : ι → Fin m) : ℝ :=
  ∑ j, geometricF (⊤ : Submodule (ZMod 2) (Fin (stageWidth s j) → ZMod 2))

theorem envelope [Fintype ρ] (M : Matrix ρ ι (ZMod 2)) (s : ι → Fin m) :
    completeSum s ≤ workflowPhi M s ∧ workflowPhi M s ≤ deficiency M + completeSum s := by
  have h (j : Fin m) := proposition_4_3 (space M s j)
  have he (j : Fin m) := geometricF_top_equiv
    (Fintype.equivFin {i : ι // (s i).val = j.val})
  constructor
  · exact Finset.sum_le_sum (fun j _ => (he j).symm.le.trans (h j).1)
  · have hu (j : Fin m) :
        geometricF (space M s j) ≤ (stageWidth s j:ℝ) - Module.finrank (ZMod 2) (space M s j) +
          geometricF (⊤ : Submodule (ZMod 2) (Fin (stageWidth s j) → ZMod 2)) :=
      (h j).2.1.trans ((h j).2.2.2.trans (add_le_add le_rfl (he j).le))
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j
    unfold space at hs
    rw [Finset.sum_add_distrib,stage_rank_deficiency_sum] at hs
    exact hs

theorem complete_eq [Fintype ρ] (M : Matrix ρ ι (ZMod 2)) (s : ι → Fin m)
    (hm : rowSpace M = ⊤) :
    workflowPhi M s = completeSum s := by
  have hr : M.rank = Fintype.card ι := by
    have he : M.rank = Module.finrank (ZMod 2) (rowSpace M) :=
      M.rank_eq_finrank_span_row
    rw [he,hm,finrank_top,Module.finrank_pi]
  obtain ⟨h1,h2⟩ := envelope M s
  rw [deficiency,hr,Nat.sub_self,Nat.cast_zero,zero_add] at h2
  exact le_antisymm h2 h1

theorem sum_le (s : ι → Fin m) (hw : ∀ j, 1 ≤ stageWidth s j) :
    completeSum s ≤ 3 * U s := by
  rw [U,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (appendix_A3 _ ⊤ (hw j)).2.1

variable (D E : Candidate ι m)

theorem rank_loss [Fintype D.ρ] [Fintype E.ρ] (hc : common D E) (he : rowSpace E.W.M = ⊤)
    {k : ℝ} (hk : 0 ≤ k) (hd : D.W.d ≤ k * completeSum D.W.stage) :
    E.S.pre ≤ factor * D.S.ad ∧
    D.S.pre ≤ factor * (k+1) * E.S.ad ∧
    D.S.lin ≤ factor * (128 * (3*k+4)) * E.S.lin := by
  obtain ⟨hs,_,_,hg,_⟩ := hc
  have hp : E.W.phi = completeSum D.W.stage :=
    (complete_eq E.W.M E.W.stage he).trans (congrArg completeSum hs.symm)
  obtain ⟨ha,hb⟩ := envelope D.W.M D.W.stage
  change completeSum D.W.stage ≤ D.W.phi at ha
  change D.W.phi ≤ D.W.d + completeSum D.W.stage at hb
  have eq : E.W.uSum = D.W.uSum := congrArg U hs.symm
  have h1 : E.W.phi ≤ D.W.phi := hp.trans_le ha
  have h2 : D.W.phi ≤ (k+1)*E.W.phi := by rw [hp]; linarith only [hb,hd]
  have h3 : D.W.psi ≤ 128 * (3*k+4) * E.W.psi := by
    have hl : 1/128 * E.W.uSum ≤ E.W.psi := packing_sum E.W.M E.W.stage
    rw [eq] at hl
    have hu : D.W.psi ≤ D.W.d + 4*D.W.uSum :=
      (objective_lower D.W.M D.W.stage _ (D.W.checkFamily_legal (Classical.choice D.W.family_exists))).trans
        (D.W.checkFamily_cost _)
    have hbase : completeSum D.W.stage ≤ 3 * D.W.uSum := sum_le _ D.W.nonempty
    linarith only [hu,hd,mul_le_mul_of_nonneg_left hbase hk,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*k+4 by positivity)]
  have fold {x y u v b : ℝ} (hu : x ≤ D2.feeConstant * D.W.γ * u)
      (hv : small * D.W.γ * v ≤ y) (hn : 0 ≤ b) (h : u ≤ b*v) :
      x ≤ factor * b * y := by
    apply hu.trans
    apply (mul_le_mul_of_nonneg_left h (mul_nonneg large_pos.le D.W.γpos.le)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (mul_nonneg factor_pos.le hn))
    unfold factor
    have hh := small_pos
    exact le_of_eq (by field_simp)
  obtain ⟨⟨a,_,b⟩,⟨_,c⟩,_⟩ := instance_bounds D
  obtain ⟨⟨e,_,f⟩,⟨g,_⟩,_⟩ := instance_bounds E
  rw [← hg] at e f g
  exact ⟨by simpa using fold f a zero_le_one (by simpa using h1),
    fold b e (by positivity) h2,fold c g (by positivity) h3⟩

end
end PaperMath.Design
