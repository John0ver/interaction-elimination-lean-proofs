module

public import PaperMath.Common.PrivateReplay

/-! Private replay is measurable on arbitrary independent tapes. Each visible decision is a countable union of finite replay events. The terminal default is abandonment. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory
variable {ι β A E T Z : Type*}

variable {Ω : Type*}
local instance countableAction [Countable ι] [Countable β] : Countable (AgentAction ι β) := by
  let code : AgentAction ι β → ι ⊕ Bool ⊕ β ⊕ Fin 3
    | .query i => .inl i
    | .sendBit b => .inr (.inl b)
    | .submit v => .inr (.inr (.inl v))
    | .takeExpertBit => .inr (.inr (.inr 0))
    | .abandon => .inr (.inr (.inr 1))
    | .stall => .inr (.inr (.inr 2))
  apply Function.Injective.countable (f := code)
  intro a b
  cases a <;> cases b <;> simp [code]

variable [MeasurableSpace Ω]

theorem by_observation {D : Type*} [Countable D] (read : Ω → D)
    (hr : ∀ d, MeasurableSet {z | read z = d}) {S : Set Ω}
    (branches : ∀ d, ∃ V : Set Ω, MeasurableSet V ∧
      ∀ z, read z = d → (z ∈ S ↔ z ∈ V)) : MeasurableSet S := by
  choose V hV he using branches
  have h : S = ⋃ d, {z | read z = d} ∩ V d := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨read z, rfl, (he _ z rfl).mp hz⟩
    · rintro ⟨d, hd, hv⟩
      exact (he d z hd).mpr hv
  rw [h]
  exact MeasurableSet.iUnion fun d => (hr d).inter (hV d)

theorem const_event (p : Prop) : MeasurableSet { _z : Ω | p } := by
  by_cases h : p <;> simp [h]


variable [Countable ι] [Countable β] [MeasurableSpace A] [MeasurableSpace E]
  (P : Rules ι β T A E) (t : T)

def action (H : History β) (b : Bool) (d : AgentAction ι β) (c : Bool) : Solo.Step ι β :=
  if b then .abandon else
  match d with
  | .query i => if P.allowed H i then .ask i else .abandon
  | .sendBit v => if P.parser H = .agent then .remember .agent v else .abandon
  | .takeExpertBit => if P.parser H = .expert then .remember .expert c else .abandon
  | .submit v => .submit v
  | .stall => .stall
  | .abandon => .abandon

theorem scan_measurable (hm : P.MeasurablePolicy) (j n : ℕ)
    (H : History β) (o r : Reads ι) (c : Move ι β) :
    MeasurableSet {z | scan (localRule P t) z j n H o r = some c} := by
  induction n generalizing H o r with
  | zero => simp [scan]
  | succ n ih =>
    let key := fun z : A × E => (P.expertAbandons t z.2 H,P.agent z.1 H o,P.expertBit t z.2 H)
    have hk : ∀ d, MeasurableSet {z | key z = d} := by
      rintro ⟨b,d,e⟩
      simp only [key,Prod.mk.injEq,Set.ofPred_and]
      exact ((hm.abandon t H b).preimage measurable_snd).inter
        (((hm.action H o d).preimage measurable_fst).inter ((hm.bit t H e).preimage measurable_snd))
    apply by_observation key hk
    rintro ⟨b,d,e⟩
    have hf (z) (hz : key z = (b,d,e)) : localRule P t z H o = action P H b d e := by
      simp only [key,Prod.mk.injEq] at hz
      rw [localRule,hz.1,hz.2.1,hz.2.2]
      rfl
    cases hd : action P H b d e with
    | remember a v =>
      refine ⟨_,ih (H ++ [.paid a v]) o r,?_⟩
      intro z hz
      simp only [Set.mem_ofPred_eq,scan,hf z hz,hd]
    | ask i =>
      cases r with
      | nil =>
        refine ⟨_,const_event (some (.inl i) = c),?_⟩
        intro z hz
        simp only [Set.mem_ofPred_eq,scan,hf z hz,hd,Option.some.injEq]
      | cons v r =>
        refine ⟨_,ih H (o ++ [v]) r,?_⟩
        intro z hz
        simp only [Set.mem_ofPred_eq,scan,hf z hz,hd]
    | submit v =>
      by_cases hu : completed H < j
      · refine ⟨_,ih (H ++ [.submitted v]) o r,?_⟩
        intro z hz
        simp only [Set.mem_ofPred_eq,scan,hf z hz,hd,hu,ite_true]
      · refine ⟨_,const_event (some (.inr v) = c),?_⟩
        intro z hz
        simp only [Set.mem_ofPred_eq,scan,hf z hz,hd,hu,ite_false,Option.some.injEq]
    | abandon | stall =>
      refine ⟨_,const_event (none = c),?_⟩
      intro z hz
      simp only [Set.mem_ofPred_eq,scan,hf z hz,hd,Option.some.injEq]

theorem choice_measurable (hm : P.MeasurablePolicy) (j : ℕ) (r : Reads ι) (c : Move ι β) :
    MeasurableSet {z | choice (localRule P t) z j r = c} := by
  have hf (d : Move ι β) : MeasurableSet {z | found (localRule P t) z j r d} := by
    simp only [found,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => scan_measurable P t hm j n [] [] r d
  let g := localRule P t
  have he : {z | choice g z j r = c} =
      {z | found g z j r c} ∪ ((⋃ d, {z | found g z j r d})ᶜ ∩ { _z | none = c}) := by
    ext z
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq]
    by_cases h : ∃ d, found g z j r d
    · rw [choice,dite_eq_left h]
      simp only [h,not_true_eq_false,false_and,or_false]
      exact ⟨fun e => e ▸ h.choose_spec,fun hc =>
        (choice_eq g z h.choose_spec).symm.trans (choice_eq g z hc)⟩
    · rw [choice,dite_eq_right h]
      exact ⟨fun e => Or.inr ⟨h,e⟩,fun hh => hh.elim (fun e => (h ⟨c,e⟩).elim) And.right⟩
  change MeasurableSet {z | choice g z j r = c}
  rw [he]
  exact (hf c).union ((MeasurableSet.iUnion hf).compl.inter (const_event _))

def rules (slot : ι → ℕ) : Rules ι β T (A × E) Unit where
  agent z H o := outward (choice (localRule P t) z (completed H) o)
  parser _ := .agent
  allowed H i := decide (slot i = completed H)
  expertBit _ _ _ := false
  expertAbandons _ _ _ := false

theorem measurable (hm : P.MeasurablePolicy) (slot : ι → ℕ) :
    (rules P t slot).MeasurablePolicy where
  action H o d := by
    apply by_observation _ (choice_measurable P t hm (completed H) o)
    intro c
    refine ⟨_,const_event (outward c = d),?_⟩
    intro z hz
    simp only [Set.mem_ofPred_eq,rules,hz]
  bit _ _ b := const_event (false = b)
  abandon _ _ b := const_event (false = b)

end
end PaperMath.Bridge.Private
