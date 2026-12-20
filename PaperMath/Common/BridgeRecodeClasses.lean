module

public import PaperMath.Common.BridgeRecodeModel

/-! Row inclusion transfers every attainable fee profile, also at a prescribed pathwise cap. Equality of row spaces therefore yields exact equality for each infimum. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ}

namespace Recode
variable (W : Workflow ι ρ m) (N : Matrix κ ι (ZMod 2))

def supports (S T : Classes ι) : Prop :=
  S.ongoing ⊆ T.ongoing ∧ S.initial ⊆ T.initial ∧ S.linear ⊆ T.linear

omit [Fintype ι] in
theorem antisymm {S T : Classes ι} (h : supports S T) (k : supports T S) : S = T := by
  have ha := Set.Subset.antisymm h.1 k.1
  have hb := Set.Subset.antisymm h.2.1 k.2.1
  have hc := Set.Subset.antisymm h.2.2 k.2.2
  cases S
  cases T
  simp only at ha hb hc
  congr

theorem better (h : rowSpace W.M ≤ rowSpace N) :
    supports (classes W) (classes (replace W N)) := by
  obtain ⟨g,hg⟩ := RankLesson.convert_rows N W.M h
  refine ⟨?_,?_,?_⟩
  · rintro f ⟨P⟩
    exact ⟨model P N g hg⟩
  · rintro f ⟨P,hp⟩
    exact ⟨model P N g hg,hp⟩
  · rintro f ⟨P,⟨Q⟩⟩
    exact ⟨model P N g hg,⟨linear P N g hg h Q⟩⟩

theorem better_limited (h : rowSpace W.M ≤ rowSpace N) (v : ℝ) :
    supports (Limited.family W v) (Limited.family (replace W N) v) := by
  obtain ⟨g,hg⟩ := RankLesson.convert_rows N W.M h
  refine ⟨?_,?_,?_⟩
  · rintro f ⟨P,hu⟩
    exact ⟨model P N g hg,preserve_cap P N g hg hu⟩
  · rintro f ⟨P,hu,hp⟩
    exact ⟨model P N g hg,preserve_cap P N g hg hu,hp⟩
  · rintro f ⟨P,hu,⟨Q⟩⟩
    exact ⟨model P N g hg,preserve_cap P N g hg hu,⟨linear P N g hg h Q⟩⟩

theorem same (h : rowSpace W.M = rowSpace N) :
    classes W = classes (replace W N) ∧
    ∀ v, Limited.family W v = Limited.family (replace W N) v := by
  refine ⟨antisymm (better W N h.le) ?_,fun v => antisymm (better_limited W N h.le v) ?_⟩
  · exact better (replace W N) W.M h.ge
  · exact better_limited (replace W N) W.M h.ge v

theorem stacked [Fintype ρ] :
    let V := replace W (Design.stacked W.M W.stage)
    classes W = classes V ∧
    (classes W).ad = (classes V).ad ∧
    (classes W).pre = (classes V).pre ∧
    (classes W).lin = (classes V).lin ∧
    ∀ v, Limited.family W v = Limited.family V v := by
  obtain ⟨he,hv⟩ := same W _ (Design.full W.M W.stage).symm
  exact ⟨he,congrArg Classes.ad he,congrArg Classes.pre he,congrArg Classes.lin he,hv⟩

end Recode

end
end PaperMath.Bridge
