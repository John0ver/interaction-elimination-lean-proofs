module

public import PaperMath.Common.BridgeCodec
public import PaperMath.Common.BridgeVisit

/-! One block with a public fixed matrix. The record determines the labels, while the noisy experiment may use an arbitrary finite adaptive program for each label. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees
variable {ι ρ : Type*} {κ : Type} [Fintype ι]

namespace Single
variable [Fintype κ] (W : Workflow ι ρ 1) (S : Matrix κ ι (ZMod 2))

omit [Fintype κ] in
theorem factor (hS : rowSpace S ≤ rowSpace W.M) :
    ∃ d : (ρ → ZMod 2) → (κ → ZMod 2), ∀ x, d (W.M.mulVec x) = S.mulVec x := by
  have h (i : κ) := exists_recordDecoder W.M
    (hS (Submodule.subset_span (show S.row i ∈ Set.range S.row from ⟨i,rfl⟩)))
  exact ⟨fun t i => (h i).choose t,fun x => funext fun i => (h i).choose_spec x⟩

variable (d : (ρ → ZMod 2) → (κ → ZMod 2)) (P : (κ → ZMod 2) → Program ι (ι → ZMod 2))

def strategy : Strategy W (κ → ZMod 2) :=
  let C : Codec (κ → ZMod 2) (Fintype.card κ) := Codec.pack (by simp [ZMod.card])
  { width := Fintype.card κ
    encode := d
    write := C.write
    parse := C.parse
    size := C.size
    recover := C.recover
    act := fun b t => (P t).liftStage id fun z => Mix.fixed (.last (z,b))
    legal := by
      intro b t
      apply Program.stage_valid
      · intro i; change (W.stage i).val = 0; omega
      · intro a i; rfl }

theorem at_zero (x : ι → ZMod 2) (b : Bool) : blockAnswer W.stage b x 0 = (x,b) := by
  simp [blockAnswer]

theorem eval (x : ι → ZMod 2) (b : Bool) (f : Bool → ℕ → ℝ) :
    (strategy W d P).avg b x f =
      (P (d (W.M.mulVec x))).eval W.p (observedBits x) (fun z n => f (decide (z = x)) n) := by
  simp only [Strategy.avg,strategy,Program.stage_avg,Mix.avg_fixed,Script.avg,at_zero,
    Prod.mk.injEq,and_true,zero_add,Function.comp_id]

def price : Profile ι := fun x _ => W.γ * Fintype.card κ +
  W.w * (P (S.mulVec x)).eval W.p (observedBits x) calls

theorem member (hS : rowSpace S ≤ rowSpace W.M)
    (hr : ∀ x, (P (S.mulVec x)).eval W.p (observedBits x) (wrong x) ≤ W.δ) :
    price W S P ∈ (classes W).linear := by
  obtain ⟨d,hd⟩ := factor W S hS
  let Q := strategy W d P
  have h : Q.Safe := by
    intro b x
    rw [show Q = strategy W d P from rfl,eval,hd]
    convert hr x using 2
    funext z n
    by_cases hz : z = x <;> simp [Strategy.failure,wrong,hz]
  let L : Q.Linear := {
    index := κ
    S := S
    legal := hS
    only := fun x y he => (hd x).trans (he.trans (hd y).symm)
    read := id
    values := hd }
  have heq : Q.fees = price W S P := by
    funext x b
    rw [avg_fee,show Q = strategy W d P from rfl,eval,hd]
    rfl
  exact heq ▸ Q.linear_mem h L

end Single

end
end PaperMath.Bridge
