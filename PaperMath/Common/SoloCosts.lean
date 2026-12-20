module

public import PaperMath.Common.ZeroRecordSimulation
public import PaperMath.Common.SingletonFee

/-! Cost of the private simulation. The observation history is
preserved even on failed paths. Both values of the initial bit are
retained when taking worst-world costs. -/
@[expose] public section
namespace PaperMath.Fees.Workflow
noncomputable section
open MeasureTheory Observation Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι} {b : Bool}

namespace Presentation
variable (Z : W.Presentation f b)

def queryCost (x : ι → ZMod 2) := W.w * ∑ i, Z.C.meanQueries x i

theorem queryCost_nonneg (x : ι → ZMod 2) : 0 ≤ Z.queryCost x :=
  mul_nonneg W.wpos.le (Finset.sum_nonneg fun i _ => Z.C.meanQueries_nonneg x i)

theorem queryCost_integral (x : ι → ZMod 2) :
    Z.queryCost x = ∫ z, W.w * ((Z.C.reads x z).length : ℝ) ∂Z.X.μ := by
  have he (z) : ((Z.C.reads x z).length:ℝ) = ∑ i, (Z.C.queries x z i:ℝ) :=
    (Experiment.sum_queries _).symm
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    Z.C.queries_integrable W.wpos W.γpos.le Z.budget x i]
  rfl

theorem fee_eq (x : ι → ZMod 2) :
    f x b = W.γ * Z.C.meanPaid x + Z.queryCost x := by
  rw [← Z.actual]
  have hp := Z.C.paid_integrable W.wpos.le W.γpos Z.budget x
  have hq := Z.C.queries_integrable W.wpos W.γpos.le Z.budget x
  unfold Experiment.Ledger.fee
  rw [integral_add (hp.const_mul _) ((integrable_finsetSum _ fun i _ => hq i).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ fun i _ => hq i]
  rfl

theorem simulation (hM : W.M = 0) (x : ι → ZMod 2) :
    let D := Z.X.solo
    (∀ j n z, Solo.run D z (Z.X.answer x) j n [] [] =
      Z.X.P.actualTrace z.1 (Z.X.M.mulVec x) z.2 (Z.X.answer x) j n [] []) ∧
    Z.X.μ.real {z : Sample Z.Agent Z.Expert ι | ∃ n H o,
      (Solo.run D z.1 (Z.X.answer x) (m-1) n [] []).evaluate (observedBits x) z.2 =
        some (.chosen (Z.X.answer x (m-1)) H o)}ᶜ ≤ W.δ ∧
    Z.queryCost x ≤ f x b := by
  have hm := Z.matrix_eq.trans hM
  refine ⟨fun j n z => Z.X.same_tree hm x z j n,?_,?_⟩
  · rw [Z.X.solo_success hm]
    exact Z.reliable x
  · rw [Z.fee_eq]
    exact le_add_of_nonneg_left (mul_nonneg W.γpos.le (Z.C.meanPaid_nonneg x))

end Presentation

universe a e
set_option linter.checkUnivs false in
abbrev Both (W : Workflow ι ρ m) (f : Profile ι) := ∀ b, Presentation.{a,e} W f b

def reduced (Z : Both.{a,e} W f) : Profile ι := fun x b => (Z b).queryCost x

theorem reduced_le (hM : W.M = 0) (Z : Both.{a,e} W f) : worst (reduced Z) ≤ worst f :=
  (worst_le _).mpr fun x b => ((Z b).simulation hM x).2.2.trans (le_worst f x b)

set_option linter.checkUnivs false in
/-- Closure under the displayed private simulation. It specifies which
actual profiles belong to the classes. No cost inequality is assumed. -/
def ContainsSolo (W : Workflow ι ρ m) (S : Classes ι) : Prop :=
  ∀ f ∈ S.ongoing, ∃ Z : Both.{a,e} W f, reduced Z ∈ S.linear

theorem ContainsSolo.nonnegative {S : Classes ι} (h : ContainsSolo.{a,e} W S)
    (f : Profile ι) (hf : f ∈ S.ongoing) : 0 ≤ worst f := by
  obtain ⟨Z,_⟩ := h f hf
  apply le_trans _ (le_worst f 0 false)
  rw [(Z false).fee_eq]
  exact add_nonneg (mul_nonneg W.γpos.le ((Z false).C.meanPaid_nonneg _))
    ((Z false).queryCost_nonneg _)

theorem ContainsSolo.equal {S : Classes ι} (h : ContainsSolo.{a,e} W S) (hM : W.M = 0)
    (hne : S.ongoing.Nonempty) : S.ad = S.pre ∧ S.pre = S.lin := by
  obtain ⟨f,hf⟩ := hne
  obtain ⟨Z,hz⟩ := h f hf
  obtain ⟨ha,hb⟩ := S.equation_22 h.nonnegative ⟨_,hz⟩
  have hc : S.lin ≤ S.ad := by
    apply Fees.lower ⟨_,hf⟩
    intro g hg
    obtain ⟨D,hd⟩ := h g hg
    exact (Fees.upper (fun v hv => h.nonnegative v (S.initial_ongoing (S.linear_initial hv)))
      hd).trans (reduced_le hM D)
  exact ⟨le_antisymm ha (hb.trans hc),le_antisymm hb (hc.trans ha)⟩

end
end PaperMath.Fees.Workflow
