module

public import PaperMath.Common.GraphJob

/-! L.15. Send the actual boundary checks in their given order. The same fixed plan has independent rows, a pathwise observation bound, pointwise reliability and the expected-fee bound. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution LinearStageLessons
variable {g : ℕ}

abbrev Boundary.spaces (P : Boundary D g) : Spaces (stage r) :=
  fun j => space P.H (stage r) j

def Boundary.order (P : Boundary D g) (j : Fin 1) :
    Fin (Module.finrank (ZMod 2) (P.spaces j)) ≃ Fin P.bits :=
  finCongr ((OneBlock.stage_rank P.H (stage r) j).trans P.full)

def Boundary.lesson (P : Boundary D g) : Data D (stage r) P.spaces where
  lifted j k := P.H.row (P.order j k)
  known j k := by
    rw [show j.val+1 = 1 by omega,prefixKnowledge_end]
    exact P.legal (Submodule.subset_span ⟨P.order j k,rfl⟩)
  independent j := by
    let E := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (OneBlock.loc (stage r) j).symm
    exact (P.independent.comp _ (P.order j).injective).map'
      E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  span_eq j := by
    change _ = space P.H (stage r) j
    rw [OneBlock.identify]
    unfold rowSpace
    rw [Submodule.map_span]
    apply congrArg (Submodule.span (ZMod 2))
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨_,⟨P.order j k,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      obtain ⟨k,rfl⟩ := (P.order j).surjective i
      exact ⟨k,rfl⟩

theorem Boundary.send (P : Boundary D g) (x : Bits r)
    (j : Fin 1) (k : Fin (Module.finrank (ZMod 2) (P.spaces j))) :
    P.lesson.recordMap (D.mulVec x) ⟨j,k⟩ = P.H.mulVec x (P.order j k) := by
  rw [Data.record_factorization]
  rfl

theorem Boundary.bits_eq (P : Boundary D g) : LinearStageExecution.size P.spaces = P.bits := by
  unfold LinearStageExecution.size Boundary.spaces
  simp only [Finset.univ_unique,Finset.sum_singleton,OneBlock.stage_rank,P.full]

theorem Boundary.mass_eq (P : Boundary D g) :
    LinearStageExecution.mass P.spaces = Graph.mass P.H :=
  (OneBlock.tker P.H (stage r)).trans (row_mass P.H)

theorem HighGirth.bits_unit (h : HighGirth D g) (P : Boundary D g) :
    (P.bits:ℝ) ≤ unitCost r / 900 := by
  have hb : (P.bits:ℝ) ≤ 4*(BCH.ell r:ℝ)^2 := by exact_mod_cast h.size P
  apply (hb.trans h.communication).trans
  exact le_of_eq (by unfold unitCost; ring)

theorem HighGirth.lesson_mass (h : HighGirth D g) (P : Boundary D g) :
    Graph.mass P.H ≤ 32*unitCost r := by
  apply (P.distance.upper h.gpos).trans
  rw [unitCost,← mul_div_assoc]
  exact h.ratio

theorem HighGirth.objective (h : HighGirth D g) (P : Boundary D g) :
    ∑ j, linearObjective (P.spaces j) ≤ 4*(16*unitCost r) := by
  rw [← cost_split,P.bits_eq,P.mass_eq]
  linarith [h.bits_unit P,h.lesson_mass P,unit_one h.pos]

theorem HighGirth.plan (h : HighGirth D g) {γ : ℝ} (hγ : 0 < γ) (P : Boundary D g) :
    let W := single D h.large hγ
    ∃ A : W.Scheme P.spaces, A.lesson = P.lesson ∧ W.Performance A (16*unitCost r) := by
  let W := single D h.large hγ
  have hr : 1 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact h.pos
  have ha := h.access hγ
  obtain ⟨A,he,hc⟩ := capped_plan_for W.M W.stage P.spaces P.lesson W.nonempty W.large
    le_rfl hr W.p W.noise W.δpos ha.1
  exact ⟨A,he,A.lesson.matrix_independent,A.lesson.matrix_legal,A.lesson.record_factorization,
    A.lesson.matrix_rank,hc,A.record_risk le_rfl,scheme_upper A hr W.wpos.le W.γpos.le ha.2.1.2
    (by linarith [unit_one h.pos]) (h.objective P) ha.2.2⟩

end
end PaperMath.Graph
