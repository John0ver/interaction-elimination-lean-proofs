module

public import PaperMath.Common.BridgeClasses
public import PaperMath.Appendix.HPrice

/-! H.10, price comparison. Reprice an actual protocol on unchanged public and private measures. The attainable expected counts for each access class stay the same. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Fees Fees.PriceWindow MeasureTheory
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

namespace Price
variable {W : Workflow ι ρ m} {f : Profile ι}

def change (W : Workflow ι ρ m) (v : ℝ) (hv : 0 < v) : Workflow ι ρ m :=
  { W with w := v, wpos := hv }

variable (P : Model W f) {v : ℝ}

theorem fee (v : ℝ) (x : ι → ZMod 2) (b : Bool) :
    Integrable ((P.C b).fee v W.γ x) (P.X b).μ ∧
    (∫ z, (P.C b).fee v W.γ x z ∂(P.X b).μ) = bill W.γ v (Workflow.counts P.view) x b := by
  have hp := (P.C b).paid_integrable W.wpos.le W.γpos (P.view b).budget x
  have hq := (P.C b).queries_integrable W.wpos W.γpos.le (P.view b).budget x
  have hi := (integrable_finsetSum Finset.univ (fun i _ => hq i)).const_mul v
  refine ⟨(hp.const_mul W.γ).add hi,?_⟩
  unfold Experiment.Ledger.fee
  rw [integral_add (hp.const_mul _) hi,integral_const_mul,integral_const_mul,
    integral_finsetSum _ fun i _ => hq i]
  rfl

def repriced (hv : 0 < v) :
    Model (change W v hv) (bill W.γ v (Workflow.counts P.view)) where
  A := P.A
  E := P.E
  X := P.X
  matrix := P.matrix
  stage := P.stage
  noise := P.noise
  bit := P.bit
  parser := P.parser
  allowed := P.allowed
  expert := P.expert
  abandonment := P.abandonment
  tapeA := P.tapeA
  tapeE := P.tapeE
  reliable := P.reliable
  C := P.C
  ends := P.ends
  integrable b x := (fee P v x b).1
  actual b x := (fee P v x b).2

def keep (hv : 0 < v) (Q : P.Linear) : (repriced P hv).Linear where
  index := Q.index
  finite := Q.finite
  S := Q.S
  legal := Q.legal
  labels := Q.labels
  code := Q.code
  phase := Q.phase
  emitted := Q.emitted

inductive Kind where
  | ongoing | initial | linear

def eligible : Kind → Prop
  | .ongoing => True
  | .initial => P.initial
  | .linear => Nonempty P.Linear

def menu (W : Workflow ι ρ m) : Kind → Set (Profile ι)
  | .ongoing => (classes W).ongoing
  | .initial => (classes W).initial
  | .linear => (classes W).linear

def stock (W : Workflow ι ρ m) (k : Kind) : Set (Counts ι) :=
  {c | ∃ (g : Profile ι) (R : Model W g), eligible R k ∧ c = Workflow.counts R.view}

theorem mem (k : Kind) : f ∈ menu W k ↔ ∃ R : Model W f, eligible R k := by
  cases k
  · exact ⟨fun ⟨R⟩ => ⟨R,trivial⟩,fun ⟨R,_⟩ => ⟨R⟩⟩
  · rfl
  · rfl

theorem subset (W : Workflow ι ρ m) (hv : 0 < v) (k : Kind) :
    stock W k ⊆ stock (change W v hv) k := by
  rintro _ ⟨g,R,h,rfl⟩
  refine ⟨_,repriced R hv,?_,rfl⟩
  cases k
  · trivial
  · exact h
  · obtain ⟨Q⟩ := h
    exact ⟨keep R hv Q⟩

theorem unchanged (W : Workflow ι ρ m) (hv : 0 < v) (k : Kind) :
    stock (change W v hv) k = stock W k :=
  Set.Subset.antisymm (subset (change W v hv) W.wpos k) (subset W hv k)

theorem image (W : Workflow ι ρ m) (k : Kind) :
    menu W k = bill W.γ W.w '' stock W k := by
  ext g
  rw [mem]
  constructor
  · rintro ⟨R,h⟩
    exact ⟨_,⟨_,R,h,rfl⟩,Workflow.prices_exact R.view⟩
  · rintro ⟨c,⟨u,R,h,rfl⟩,rfl⟩
    rw [Workflow.prices_exact]
    exact ⟨R,h⟩

end Price

end
end PaperMath.Bridge
