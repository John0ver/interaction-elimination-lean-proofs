module

public import PaperMath.Common.BridgeRecode
public import PaperMath.Common.BridgeLimited

/-! Transfer the original policy without changing the two independent tape laws or prices. A fixed label and its exact initial encoder are retained. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Observation MeasureTheory
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ}

namespace Recode
variable {W : Workflow ι ρ m} {f : Profile ι}

def replace (W : Workflow ι ρ m) (N : Matrix κ ι (ZMod 2)) : Workflow ι κ m where
  M := N
  stage := W.stage
  nonempty := W.nonempty
  large := W.large
  p := W.p
  noise := W.noise
  δ := W.δ
  δpos := W.δpos
  w := W.w
  wpos := W.wpos
  γ := W.γ
  γpos := W.γpos

variable (P : Model W f) (N : Matrix κ ι (ZMod 2))
  (g : (κ → ZMod 2) → (ρ → ZMod 2)) (hg : ∀ x, g (N.mulVec x) = W.M.mulVec x)

theorem realizes (b : Bool) (x : ι → ZMod 2) (hg : ∀ x, g (N.mulVec x) = W.M.mulVec x) :
    g (N.mulVec x) = (P.X b).M.mulVec x := by
  rw [P.matrix b,hg]

def model (hg : ∀ x, g (N.mulVec x) = W.M.mulVec x) : Model (replace W N) f where
  A := P.A
  E := P.E
  X b := experiment (P.X b) N g
  matrix _ := rfl
  stage := P.stage
  noise := P.noise
  bit := P.bit
  parser := P.parser
  allowed := P.allowed
  expert b := by
    funext t e H
    exact congrFun (congrFun (congrFun (P.expert b) (g t)) e) H
  abandonment b := by
    funext t e H
    exact congrFun (congrFun (congrFun (P.abandonment b) (g t)) e) H
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable b := reliability _ N g (fun x => realizes P N g b x hg) (P.reliable b)
  C b := ledger N g (P.C b) (fun x => realizes P N g b x hg)
  ends b x := by
    filter_upwards [P.ends b x] with z hz
    obtain ⟨H,hH⟩ := hz
    exact ⟨H,(endpoint_iff N g (fun x => realizes P N g b x hg) (P.C b) x z H).mpr hH⟩
  integrable := P.integrable
  actual := P.actual

def linear (hg : ∀ x, g (N.mulVec x) = W.M.mulVec x)
    (h : rowSpace W.M ≤ rowSpace N) (Q : P.Linear) : (model P N g hg).Linear where
  index := Q.index
  finite := Q.finite
  S := Q.S
  legal := Q.legal.trans h
  labels b := label _ N g (fun x => realizes P N g b x hg) (Q.labels b)
  code b := code N g (P.C b) (fun x => realizes P N g b x hg) (Q.code b)
  phase := Q.phase
  emitted b x := by
    filter_upwards [Q.emitted b x] with z hz
    obtain ⟨H,hH,hw⟩ := hz
    exact ⟨H,(endpoint_iff N g (fun x => realizes P N g b x hg) (P.C b) x z H).mpr hH,hw⟩

theorem preserve_cap (hg : ∀ x, g (N.mulVec x) = W.M.mulVec x)
    {v : ℝ} (h : P.Limited v) : (model P N g hg).Limited v := by
  intro b x z
  obtain ⟨H,hH,ht⟩ := h b x z
  exact ⟨H,(endpoint_iff N g (fun x => realizes P N g b x hg) (P.C b) x z H).mpr hH,ht⟩

end Recode

end
end PaperMath.Bridge
