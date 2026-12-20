module

public import PaperMath.Common.BridgePrescribed
public import PaperMath.Appendix.L3
public import PaperMath.Appendix.L4

/-! Equations L.10 and L.19. Use the prescribed short check matrices, also when the graph bases vary by stage and earlier words mask the records. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph
variable {m n r g : ℕ} {γ : ℝ}

theorem cost_L10 {D : Matrix (Fin n) (Fin r) (ZMod 2)} (h : HighGirth D g)
    (hγ : 0 < γ) :
    let W := single D h.large hγ
    let S := classes W
    (lowerCoeff * γ * scale r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ upperCoeff * γ * scale r) ∧
    ∃ (P : Boundary D g) (A : Strategy W (Rows W P.spaces → ZMod 2)),
      P.bits ≤ 4 * BCH.ell r^2 ∧ Taught W P.lesson A ∧
      worst A.fees ≤ upperCoeff * γ * scale r := by
  obtain ⟨_,P,_⟩ := boundary_basis h.2.1.1.1 h.2.1.2.2.2.2
  let W := single D h.large hγ
  obtain ⟨A,ha,hf⟩ := taught_access W P.lesson (by linarith [unit_one h.pos])
    (h.access hγ) (h.objective P)
  have hu : worst A.fees ≤ upperCoeff * γ * scale r := by
    obtain ⟨hl,hr⟩ := unit_compare h.pos
    apply le_trans _ (compare_units hγ hl hr).2
    exact hf.trans_eq (by change FixedLesson.constant * γ * (16 * unitCost r) = _
                          unfold upperCoeff
                          ring)
  refine ⟨infimum_bounds (classes W) ?_ ha.member hu,P,A,h.size P,ha,hu⟩
  intro f hm
  exact lower_at_scale h hγ f false ((presented W).ongoing f hm).some

theorem cost_L19 (F : Family m r) (hγ : 0 < γ) :
    let W := F.job hγ
    let S := classes W
    (lowerCoeff * γ * fullScale m r ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
      S.lin ≤ upperCoeff * γ * fullScale m r) ∧
    ∃ (P : F.Checks) (A : Strategy W (Rows W (F.checked P).spaces → ZMod 2)),
      F.bits P ≤ m * (4 * BCH.ell r^2) ∧
      Taught W ((F.checked P).lesson (F.legal P)) A ∧
      worst A.fees ≤ upperCoeff * γ * fullScale m r := by
  obtain ⟨P⟩ := F.checks
  let W := F.job hγ
  obtain ⟨A,ha,hf⟩ := taught_access W ((F.checked P).lesson (F.legal P))
    (by linarith [(calibrated_compare m F.pos).1]) (F.access hγ) (F.objective P)
  have hu : worst A.fees ≤ upperCoeff * γ * fullScale m r := by
    obtain ⟨_,hl,hr⟩ := calibrated_compare m F.pos
    apply le_trans _ (compare_units hγ hl hr).2
    exact hf.trans_eq (by change FixedLesson.constant * γ * (16 * calibrated m r) = _
                          unfold upperCoeff
                          ring)
  refine ⟨infimum_bounds (classes W) ?_ ha.member hu,P,A,F.bits_bound P,ha,hu⟩
  intro f hm
  exact F.lower hγ f false ((presented W).ongoing f hm).some

end
end PaperMath.Bridge
