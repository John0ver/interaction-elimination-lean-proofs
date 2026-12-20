module

public import PaperMath.Common.BridgeClasses
public import PaperMath.Common.BridgeLedger

/-! Initial strategies are genuine protocols. The final public word is the one originally sent, also on early wrong submissions. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees MeasureTheory
variable {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}

namespace Strategy
variable [Fintype M] (P : Strategy W M)

def Safe : Prop := ∀ b x, P.avg b x failure ≤ W.δ

theorem last_word (b : Bool) (x : ι → ZMod 2) (z : Sample P.Seed Unit ι) :
    ∃ H, endpoint (P.C b) x z H ∧ paidWord H = P.write (P.encode (W.M.mulVec x)) := by
  obtain ⟨j,hj,n,v,K,he,hw,_,ht⟩ := P.terminal b x z
  refine ⟨K,⟨?_,n,?_⟩,hw⟩
  · rw [← paidWord_length,hw,P.size]; rfl
  · exact Path.stops_of_submission (observedBits x) (P.X b).P z.1.1 (W.M.mulVec x)
      () ((P.X b).answer x) _ _ n [] [] z.2 he hj (Nat.zero_le _) ht

def model (h : P.Safe) : Model W P.fees where
  A := P.Seed
  E := Unit
  X := P.X
  matrix _ := rfl
  stage _ := rfl
  noise _ := rfl
  bit _ := rfl
  parser _ := rfl
  allowed _ := rfl
  expert _ := rfl
  abandonment _ := rfl
  tapeA _ := rfl
  tapeE _ := rfl
  reliable b x := (P.actual_risk b x).trans_le (h b x)
  C := P.C
  ends b x := Filter.Eventually.of_forall fun z => by
    obtain ⟨K,hK,_⟩ := P.last_word b x z
    exact ⟨K,hK⟩
  integrable := P.integrable
  actual := P.actual_fee

omit [Fintype ι] [Fintype M] in
theorem phase_scan {β : Type*} (q : Script ι β) (d : ℕ) (r : Reads ι) {B : Prop} (h : B) :
    AtLeaf B (q.scan d r) := by
  induction q generalizing d r with
  | last => exact h
  | step b q ih =>
    cases d with
    | zero => exact h
    | succ n => exact ih _ _
  | ask i k ih =>
    cases r with
    | nil => exact h
    | cons v r => exact ih v.2 _ _

theorem phase (h : P.Safe) :
    (P.model h).initialAt (fun w => P.width ≤ w.length) := by
  intro b a H r
  change AtLeaf (P.width ≤ (paidWord H).length) ((P.lesson b).rules.agent a H r)
  rw [Lesson.rules]
  dsimp only
  split
  · rename_i ht
    exact Nat.not_le_of_lt ht
  · rename_i hn
    exact phase_scan _ _ _ (Nat.le_of_not_lt hn)

theorem initial_mem (h : P.Safe) : P.fees ∈ (classes W).initial :=
  ⟨P.model h,_,P.phase h⟩

structure Linear (P : Strategy W M) where
  index : Type
  [finite : Fintype index]
  S : Matrix index ι (ZMod 2)
  legal : rowSpace S ≤ rowSpace W.M
  only : ∀ x y, S.mulVec x = S.mulVec y → P.encode (W.M.mulVec x) = P.encode (W.M.mulVec y)
  read : M → (index → ZMod 2)
  values : ∀ x, read (P.encode (W.M.mulVec x)) = S.mulVec x

def code (L : P.Linear) (b : Bool) : Experiment.InitialEncoding (P.C b) L.S where
  emit _ x := some (P.write (P.encode (W.M.mulVec x)))
  decode _ w := L.read (P.parse w)
  leaf w := P.width ≤ w.length
  firstLeaf _ _ w hw := by
    cases hw
    rw [P.size]
    exact ⟨le_rfl,fun v hv hl => hv.eq_of_length_le (by rw [P.size]; exact hl)⟩
  lossless _ x w hw := by cases hw; rw [P.recover,L.values]
  normal _ := by simp
  success _ := Filter.Eventually.of_forall fun _ _ => rfl
  charged _ := Filter.Eventually.of_forall fun _ w hw => by cases hw; rw [P.size]; exact le_rfl

def linearModel (h : P.Safe) (L : P.Linear) : (P.model h).Linear where
  index := L.index
  finite := L.finite
  S := L.S
  legal := L.legal
  labels b := by
    intro x y hxy e H
    change (P.write (P.encode (W.M.mulVec x)))[(paidWord H).length]?.getD false =
      (P.write (P.encode (W.M.mulVec y)))[(paidWord H).length]?.getD false
    rw [L.only x y hxy]
  code := P.code L
  phase _ := P.phase h
  emitted b x := Filter.Eventually.of_forall fun z => by
    obtain ⟨H,hH,hw⟩ := P.last_word b x z
    refine ⟨H,hH,?_⟩
    rw [hw]
    simp [code,P.size]

theorem linear_mem (h : P.Safe) (L : P.Linear) : P.fees ∈ (classes W).linear :=
  ⟨P.model h,⟨P.linearModel h L⟩⟩

end Strategy

end
end PaperMath.Bridge
