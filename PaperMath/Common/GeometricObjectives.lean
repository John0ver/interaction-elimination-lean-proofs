module

public import PaperMath.Appendix.ACertificateProperties
public import PaperMath.Common.Orthogonality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace PaperMath

variable {ι : Type*} [Fintype ι]

noncomputable section

def cellDeficit (C : Set (ι → ZMod 2)) : ℝ := by
  classical
  exact (Fintype.card ι : ℝ) - Real.logb 2 (C.toFinset.card : ℝ)

def meanCertificate (C : Set (ι → ZMod 2)) : ℝ := by
  classical
  exact (∑ z ∈ C.toFinset, tau z C) / (C.toFinset.card : ℝ)

def cellObjective (C : Set (ι → ZMod 2)) : ℝ := cellDeficit C + meanCertificate C

def AdmissibleCell (W : Submodule (ZMod 2) (ι → ZMod 2))
    (C : Set (ι → ZMod 2)) : Prop :=
  C.Nonempty ∧ Saturated C (orthogonal (K := ZMod 2) (ι := ι) W)

theorem exists_optimalCell (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ C, AdmissibleCell W C ∧ ∀ D, AdmissibleCell W D → cellObjective C ≤ cellObjective D := by
  classical
  let candidates : Finset (Set (ι → ZMod 2)) := Finset.univ.filter (AdmissibleCell W)
  have hnonempty : candidates.Nonempty := by
    refine ⟨Set.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨Set.univ_nonempty, fun _ _ _ _ => Set.mem_univ _⟩
  obtain ⟨C, hC, hmin⟩ := candidates.exists_min_image cellObjective hnonempty
  refine ⟨C, (Finset.mem_filter.mp hC).2, ?_⟩
  intro D hD
  exact hmin D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)

def optimalCell (W : Submodule (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2) :=
  Classical.choose (exists_optimalCell W)

theorem optimalCell_spec (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    AdmissibleCell W (optimalCell W) ∧
      ∀ D, AdmissibleCell W D → cellObjective (optimalCell W) ≤ cellObjective D :=
  Classical.choose_spec (exists_optimalCell W)

/-- The paper's nonlinear geometric value F, equation (2.5). -/
def geometricF (W : Submodule (ZMod 2) (ι → ZMod 2)) : ℝ :=
  cellObjective (optimalCell W)

theorem geometricF_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {C : Set (ι → ZMod 2)} (hC : AdmissibleCell W C) : geometricF W ≤ cellObjective C :=
  (optimalCell_spec W).2 C hC

def linearObjective (V : Submodule (ZMod 2) (ι → ZMod 2)) : ℝ :=
  (Module.finrank (ZMod 2) V : ℝ) +
    tau 0 (orthogonal (K := ZMod 2) (ι := ι) V : Set (ι → ZMod 2))

theorem exists_optimalSubspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ V, V ≤ W ∧ ∀ U, U ≤ W → linearObjective V ≤ linearObjective U := by
  classical
  let : Finite (Submodule (ZMod 2) (ι → ZMod 2)) :=
    Finite.of_injective (fun V : Submodule (ZMod 2) (ι → ZMod 2) =>
      (V : Set (ι → ZMod 2))) SetLike.coe_injective
  let : Fintype (Submodule (ZMod 2) (ι → ZMod 2)) := Fintype.ofFinite _
  let candidates : Finset (Submodule (ZMod 2) (ι → ZMod 2)) :=
    Finset.univ.filter fun V => V ≤ W
  have hnonempty : candidates.Nonempty :=
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le⟩⟩
  obtain ⟨V, hV, hmin⟩ := candidates.exists_min_image linearObjective hnonempty
  refine ⟨V, (Finset.mem_filter.mp hV).2, ?_⟩
  intro U hU
  exact hmin U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)

def optimalSubspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) := Classical.choose (exists_optimalSubspace W)

theorem optimalSubspace_spec (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    optimalSubspace W ≤ W ∧
      ∀ U, U ≤ W → linearObjective (optimalSubspace W) ≤ linearObjective U :=
  Classical.choose_spec (exists_optimalSubspace W)

/-- The paper's fixed-linear geometric value G, equation (2.6). -/
def geometricG (W : Submodule (ZMod 2) (ι → ZMod 2)) : ℝ :=
  linearObjective (optimalSubspace W)

theorem geometricG_le {W V : Submodule (ZMod 2) (ι → ZMod 2)} (hVW : V ≤ W) :
    geometricG W ≤ linearObjective V := (optimalSubspace_spec W).2 V hVW

end
end PaperMath
