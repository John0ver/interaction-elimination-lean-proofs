module

public import PaperMath.Common.PrivateLedger
public import PaperMath.Common.SoloCosts

/-! The private simulation belongs to the original protocol class with zero paid bits. It keeps the precise observation expense on each world and each agent bit. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι ρ β : Type*} [Fintype ι] {m : ℕ}

open Fees

variable {W : Workflow ι ρ m} {f : Profile ι} {b : Bool}

theorem fee (Z : W.Presentation f b) (hm : Z.X.M = 0) (h : Ends Z.C)
    (x : ι → ZMod 2) :
    Integrable ((ledger Z.C hm h).fee W.w W.γ x) (localExperiment Z.X).μ ∧
      (∫ z, (ledger Z.C hm h).fee W.w W.γ x z ∂(localExperiment Z.X).μ) = Z.queryCost x := by
  let g (z : Sample Z.Agent Z.Expert ι) := W.w * ∑ i, (Z.C.queries x z i : ℝ)
  have hi := Z.C.queries_integrable W.wpos W.γpos.le Z.budget x
  have hint : Integrable g Z.X.μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul W.w
  have eq : (ledger Z.C hm h).fee W.w W.γ x = g ∘ old := by
    funext z
    simp [Experiment.Ledger.fee,Experiment.Ledger.queries,ledger,g]
  rw [eq]
  obtain ⟨hf,he⟩ := same_mean Z.X g hint
  refine ⟨hf,he.trans ?_⟩
  unfold g
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  rfl

variable (P : Model W f) (hm : W.M = 0)

def model (hm : W.M = 0) : Model W (Workflow.reduced P.view) where
  A := P.A × P.E
  E := Unit
  X b := localExperiment (P.X b)
  matrix := P.matrix
  stage := P.stage
  noise := P.noise
  bit := P.bit
  parser _ := rfl
  allowed b := by
    funext H i
    change decide (((P.X b).stage i).val = completed H) =
      decide (((P.X false).stage i).val = completed H)
    rw [P.stage b,P.stage false]
  expert _ := rfl
  abandonment _ := rfl
  tapeA b := by
    change (P.X b).privateA.prod (P.X b).privateE =
      (P.X false).privateA.prod (P.X false).privateE
    rw [P.tapeA b,P.tapeE b]
  tapeE _ := rfl
  reliable b := reliable _ ((P.matrix b).trans hm) (P.reliable b)
  C b := ledger (P.C b) ((P.matrix b).trans hm) (P.ends b)
  ends b := closed (P.C b) ((P.matrix b).trans hm) (P.ends b)
  integrable b x := (fee (P.view b) ((P.matrix b).trans hm) (P.ends b) x).1
  actual b x := (fee (P.view b) ((P.matrix b).trans hm) (P.ends b) x).2

def code (b : Bool) : Experiment.InitialEncoding ((model P hm).C b)
    (0 : Matrix Empty ι (ZMod 2)) where
  emit _ _ := some []
  decode _ _ := 0
  leaf _ := True
  firstLeaf _ _ _ he := by
    cases he
    exact ⟨trivial,fun v hv _ => hv.eq_of_length_le (Nat.zero_le _)⟩
  lossless _ _ _ _ := by funext i; exact Empty.elim i
  normal _ := by simp
  success _ := Filter.Eventually.of_forall fun _ _ => rfl
  charged _ := Filter.Eventually.of_forall fun _ _ he => by cases he; exact Nat.zero_le _

omit [Fintype ι] in
theorem silent (c : Move ι β) : AtLeaf True (outward c) := by
  rcases c with _ | (i|v) <;> trivial

def linear : (model P hm).Linear where
  index := Empty
  S := 0
  legal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_⟩
    exact Empty.elim i
  labels _ _ _ _ _ _ := rfl
  code := code P hm
  phase _ _ _ _ _ := silent _
  emitted b x := by
    filter_upwards [(model P hm).ends b x] with z hz
    obtain ⟨H,hH⟩ := hz
    have hw : paidWord H = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [paidWord_length]
      exact hH.1
    exact ⟨H,hH,by simp [code,hw]⟩

theorem simulate (hm : W.M = 0) :
    Workflow.reduced P.view ∈ (classes W).linear ∧ worst (Workflow.reduced P.view) ≤ worst f :=
  ⟨⟨model P hm,⟨linear P hm⟩⟩,Workflow.reduced_le hm P.view⟩

theorem contains (hm : W.M = 0) : Workflow.ContainsSolo.{0,0} W (classes W) := by
  rintro f ⟨R⟩
  exact ⟨R.view,(simulate R hm).1⟩

end
end PaperMath.Bridge.Private
