module

public import PaperMath.Common.BridgeEvidenceTrace

/-! Success before each stopping index, the actual charged word and all observations are invariant under a bijection of the submission alphabet. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation MeasureTheory Fees
variable {ι β T A E : Type*}

namespace Coordinates

variable (e : β ≃ β) (P : Rules ι β T A E) (t : T) (u : ℕ → β)
  (j : ℕ) (z : Sample A E ι) (x : ι → Bool)

theorem decode {n : ℕ} {H : History β} {o : Reads ι}
    (he : (rules e P).finiteTrace z.1.1 t z.1.2 (e ∘ u) j n z.2 x =
      some (.chosen ((e ∘ u) j) H o)) :
    P.finiteTrace z.1.1 t z.1.2 u j n z.2 x = some (.chosen (u j) (hist e.symm H) o) := by
  rw [finite] at he
  have h := congrArg (Option.map (trace (ι := ι) e.symm)) he
  rw [Option.map_map,show trace (ι := ι) e.symm ∘ trace e = id from funext (trace_back e),
    Option.map_id] at h
  simpa only [id_eq,Option.map_some,trace,Function.comp_apply,Equiv.symm_apply_apply] using h

theorem success :
    (rules e P).eventualEvent t (e ∘ u) j x (some (.chosen ((e ∘ u) j))) =
      P.eventualEvent t u j x (some (.chosen (u j))) := by
  ext w
  constructor
  · intro h
    obtain ⟨n,H,o,hf,_⟩ := (rules e P).successTrace_witness _ _ _ _ w h
    refine ⟨n,?_⟩
    rw [← Rules.finiteTrace_erase,decode e P t u j w x hf]
    rfl
  · intro h
    obtain ⟨n,H,o,hf,_⟩ := P.successTrace_witness _ _ _ _ w h
    refine ⟨n,?_⟩
    rw [← Rules.finiteTrace_erase,finite,hf]
    rfl

theorem stop {n : ℕ} {H : History β} {o : Reads ι}
    (h : Path.stop x P z.1.1 t z.1.2 u j n [] [] z.2 = some (H,o)) :
    Path.stop x (rules e P) z.1.1 t z.1.2 (e ∘ u) j n [] [] z.2 = some (hist e H,o) := by
  have he := finished e P z.1.1 t z.1.2 u x j n [] [] z.2
  rw [h] at he
  exact he

theorem initial {a : A} {H : History β} {o : Reads ι} {q : List Bool → Prop}
    (h : ∀ K, AtLeaf (q (paidWord K)) (P.agent a K o)) :
    AtLeaf (q (paidWord H)) ((rules e P).agent a H o) := by
  simp only [rules,phase]
  simpa only [paid] using h (hist e.symm H)

end Coordinates

end
end PaperMath.Bridge
