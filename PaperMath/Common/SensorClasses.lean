module

public import PaperMath.Common.SensorPrice
public import PaperMath.Common.SensorLinear

/-! The enlarged protocol classes in Proposition N.1. A policy can name any finite family of supplied tests. A test key fixes its public block, parity and noise for both private bits. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation


open Transcript Transcript.Protocol LocalParity Fees MeasureTheory
universe u
variable {ι : Type u} {ρ : Type*} [Fintype ι] {s m : ℕ} {W : Workflow ι ρ m}

/-- The extra public tools at a given block. All original single-coordinate
tools are available independently of this predicate. -/
structure Menu (W : Workflow ι ρ m) (s : ℕ) where
  extra : Fin m → Tool ι s → Prop

namespace Menu
variable (U : Menu W s)

def legal (j : Fin m) (t : Tool ι s) : Prop :=
  t.allowed W.stage j.val ∧ (U.extra j t ∨
    ∃ i, W.stage i = j ∧ t.support = {i} ∧ t.noise = W.p i)

theorem singleton (hs : 1 ≤ s) (i : ι) :
    U.legal (W.stage i) (Tool.singleton hs W.p W.noise i) := by
  refine ⟨?_,Or.inr ⟨i,rfl,rfl,rfl⟩⟩
  intro a ha
  have he : a = i := Finset.mem_singleton.mp ha
  rw [he]

/-- The arity and locality witnesses exist for every legal query, even the
empty parity. Its bookkeeping label may be any coordinate of the block. -/
theorem marking (hs : 1 ≤ s) {j : Fin m} {t : Tool ι s} (ht : U.legal j t) :
    ∃ c : Finset ι, c.Nonempty ∧ c.card ≤ s ∧ (∀ i ∈ c, W.stage i = j) ∧
      ∀ x y : ι → ZMod 2, (∀ i ∈ c, x i = y i) → t.trueBit x = t.trueBit y := by
  have hsup : ∃ c : Finset ι, t.support ⊆ c ∧ c.Nonempty ∧ c.card ≤ s ∧
      ∀ i ∈ c, W.stage i = j := by
    by_cases hn : t.support.Nonempty
    · exact ⟨t.support,Finset.Subset.refl _,hn,t.arity,fun i hi => Fin.ext (ht.1 i hi)⟩
    have h : 0 < Fintype.card {i // (W.stage i).val = j.val} := W.nonempty j
    obtain ⟨i,hi⟩ := Fintype.card_pos_iff.mp h
    refine ⟨{i},?_,Finset.singleton_nonempty _,by simpa using hs,?_⟩
    · exact fun k hk => False.elim (hn ⟨k,hk⟩)
    · intro k hk
      rw [Finset.mem_singleton.mp hk]
      exact Fin.ext hi
  obtain ⟨c,sub,ne,card,loc⟩ := hsup
  refine ⟨c,ne,card,loc,?_⟩
  intro x y he
  exact congrArg LocalParity.read (Finset.sum_congr rfl fun i _ => he i.val (sub i.property))

end Menu

def endpoint {I A E : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace E]
    {X : Experiment ι ρ I A E m} (C : X.Ledger) (x : ι → ZMod 2)
    (z : Sample A E I) (H : History (BlockAnswer ι)) : Prop :=
  paidLength H = C.paid x z ∧
  ∃ n, Bridge.Path.stop (X.data x) X.P z.1.1 (X.M.mulVec x) z.1.2 (X.answer x)
    (m-1) n [] [] z.2 = some (H,C.reads x z)

structure Model (U : Menu W s) (f : Profile ι) where
  Key : Type u
  [finiteKey : Fintype Key]
  A : Type
  E : Type
  [spaceA : MeasurableSpace A]
  [spaceE : MeasurableSpace E]
  X : Bool → Experiment ι ρ Key A E m
  matrix : ∀ b, (X b).M = W.M
  stage : ∀ b, (X b).stage = W.stage
  supplied : ∀ k, ∃ j t, U.legal j t ∧ ∀ b, (X b).slot k = j ∧
    (X b).p k = t.noise ∧ ∀ x, (X b).data x k = t.trueBit x
  arity : ∀ b k, ((X b).cover k).card ≤ s
  bit : ∀ b, (X b).u = b
  parser : ∀ b, (X b).P.parser = (X false).P.parser
  allowed : ∀ b, (X b).P.allowed = (X false).P.allowed
  expert : ∀ b, (X b).P.expertBit = (X false).P.expertBit
  abandonment : ∀ b, (X b).P.expertAbandons = (X false).P.expertAbandons
  tapeA : ∀ b, (X b).privateA = (X false).privateA
  tapeE : ∀ b, (X b).privateE = (X false).privateE
  reliable : ∀ b, (X b).Reliable W.δ
  C : ∀ b, (X b).Ledger
  ends : ∀ b x, ∀ᵐ z ∂(X b).μ, ∃ H, endpoint (C b) x z H
  integrable : ∀ b x, Integrable ((C b).bill W.w W.γ x) (X b).μ
  actual : ∀ b x, (∫ z, (C b).bill W.w W.γ x z ∂(X b).μ) = f x b

attribute [instance] Model.spaceA Model.spaceE Model.finiteKey

variable {U : Menu W s}

namespace Model
variable {f : Profile ι} (P : Model U f)

def initialAt (leaf : List Bool → Prop) : Prop :=
  ∀ b a H r, Bridge.AtLeaf (leaf (paidWord H)) ((P.X b).P.agent a H r)

def initial : Prop := ∃ leaf, P.initialAt leaf

structure Linear (P : Model U f) where
  index : Type
  [finite : Fintype index]
  S : Matrix index ι (ZMod 2)
  legal : rowSpace S ≤ rowSpace W.M
  labels : ∀ b, (P.X b).LabelBits S
  code : ∀ b, Experiment.InitialEncoding (P.C b) S
  phase : ∀ b, P.initialAt (code b).leaf
  emitted : ∀ b x, ∀ᵐ z ∂(P.X b).μ, ∃ H, endpoint (P.C b) x z H ∧
    (code b).emit z.1 x = if (code b).leaf (paidWord H) then some (paidWord H) else none


end Model

def classes (U : Menu W s) : Classes ι where
  ongoing := {f | Nonempty (Model U f)}
  initial := {f | ∃ P : Model U f, P.initial}
  linear := {f | ∃ P : Model U f, Nonempty P.Linear}
  initial_ongoing := by rintro f ⟨P,_⟩; exact ⟨P⟩
  linear_initial := by rintro f ⟨P,⟨Q⟩⟩; exact ⟨P,_,Q.phase false⟩

end
end PaperMath.Sensors
