module

public import PaperMath.Common.BridgeViewIntegration
public import PaperMath.Common.ViewChain

/-! B.41 on actual unrestricted executions. Recover both lists at opening from earlier truths and the raw binary transcript on full success. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Observation Observation.Experiment Transcript Transcript.Protocol Transcript.QueryTree MeasureTheory Filter TranscriptEntropy
variable {ι β ρ A E : Type*} {m : ℕ}

namespace ViewTest

namespace Opening
variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E m)

/-- Replay all the way through the preceding block. A correct raw word
and a fixed array of earlier noise recover both the public and private lists. -/
theorem same_prior (a : A) (e : E) (j : Fin m) (x y : ι → ZMod 2)
    (he : ∀ i, (X.stage i).val ≤ j.val → x i = y i)
    (L K : Public ι) (u v : List (ι × Bool)) (T : List Bool)
    (hl : paidWord L <+: T) (hk : paidWord K <+: T)
    (n : ℕ) (H : Public ι) (o : List (ι × Bool)) (hH : completed H ≤ j.val) (w : ℕ → ι → Bool)
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val n H o).evaluate
      (observedBits x) w = some (.chosen (X.answer x j.val) L u))
    (hy : (X.P.actualTrace a (X.M.mulVec y) e (X.answer y) j.val n H o).evaluate
      (observedBits y) w = some (.chosen (X.answer y j.val) K v)) :
    L = K ∧ u = v := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at hx
  | succ n ih =>
    rw [Rules.actualTrace] at hx hy
    split at hx
    · contradiction
    split at hy
    · contradiction
    cases hd : X.P.agent a H o with
    | query i =>
      simp only [hd] at hx hy
      by_cases hi : X.P.allowed H i = true
      · have hs : (X.stage i).val = completed H := X.localQueries H i hi
        have hbit := (observedBits_eq_iff x y i).mpr (he i (hs.trans_le hH))
        rw [ite_eq_left hi,QueryTree.evaluate,hbit] at hx
        rw [ite_eq_left hi,QueryTree.evaluate] at hy
        exact ih _ _ hH _ hx hy
      · simp [hi,QueryTree.evaluate] at hx
    | sendBit b =>
      simp only [hd] at hx hy
      split at hx
      · rename_i hp
        rw [ite_eq_left hp] at hy
        exact ih _ _ (by rw [completed_paid]; exact hH) _ hx hy
      · contradiction
    | takeExpertBit =>
      simp only [hd] at hx hy
      split at hx
      · rename_i hp
        rw [ite_eq_left hp] at hy
        have hbit := same_next_bit (X.recover_expert_bit a e j n H o hH w x L u T hl hx)
          (X.recover_expert_bit a e j n H o hH w y K v T hk hy)
        rw [hbit] at hx
        exact ih _ _ (by rw [completed_paid]; exact hH) _ hx hy
      · contradiction
    | submit b =>
      rcases hH.eq_or_lt with hj | hj
      · simp only [hd,hj,ite_true,QueryTree.evaluate,Option.some.injEq,
          PrefixTrace.chosen.injEq] at hx hy
        exact ⟨hx.2.1.symm.trans hy.2.1,hx.2.2.symm.trans hy.2.2⟩
      simp only [hd,ite_eq_right hj.ne] at hx hy
      split at hx
      · split at hy
        · exact ih _ _ (by rw [completed_submitted]; exact hj) _ hx hy
        · contradiction
      · contradiction
    | abandon | stall => simp [hd,QueryTree.evaluate] at hx

abbrev State (ι : Type*) := Public ι × List (ι × Bool)

def arrival (z : Sample A E ι) (x : ι → ZMod 2) : ℕ → Option (State ι)
  | 0 => some ([],[])
  | j+1 => match X.P.successTrace (X.M.mulVec x) (X.answer x) j (observedBits x) z with
    | some (.chosen v H o) => some (H ++ [.submitted v],o)
    | _ => none

def raw (z : Sample A E ι) (x : ι → ZMod 2) : List Bool :=
  match X.P.successTrace (X.M.mulVec x) (X.answer x) (m-1) (observedBits x) z with
  | some (.chosen _ H _) => paidWord H
  | _ => []

theorem project (z : Sample A E ι) (x : ι → ZMod 2) (j : Fin m)
    (hz : z ∈ X.G x (m-1)) :
    ∃ k H o, X.tr k z x j.val = some (.chosen (X.answer x j.val) H o) ∧
      paidWord H <+: raw X z x ∧
      arrival X z x (j.val+1) = some (H ++ [.submitted (X.answer x j.val)],o) := by
  obtain ⟨k,L,u,hk,hL⟩ := X.P.successTrace_witness _ _ _ _ z hz
  obtain ⟨H,o,hd,_,_,he,_⟩ := X.P.project_signed_trace z.1.1 (X.M.mulVec x)
    z.1.2 (X.answer x) (m-1) j.val (by omega) (X.blockMask j) (X.blockMask_ends j)
    k z.2 (observedBits x) L u hk
  have hp := X.P.chosen_history_prefix _ _ _ _ _ _ _ _ _ _ _ hk H hd
  refine ⟨k,H,o,he,?_,?_⟩
  · rw [raw,hL]
    exact paid_prefix hp
  · rw [arrival,X.P.successTrace_eq _ _ _ _ z k H o he]

theorem recover (z : Sample A E ι) (j : Fin m) (x y : ι → ZMod 2)
    (hx : z ∈ X.G x (m-1)) (hy : z ∈ X.G y (m-1))
    (he : X.earlier j x = X.earlier j y) (ht : raw X z x = raw X z y) :
    arrival X z x j.val = arrival X z y j.val := by
  cases hj : j.val with
  | zero => rfl
  | succ l =>
    let i : Fin m := ⟨l,by omega⟩
    obtain ⟨n,H,o,h₁,h₂,h₃⟩ := project X z x i hx
    obtain ⟨k,L,p,h₄,h₅,h₆⟩ := project X z y i hy
    have ha := X.P.chosen_stable _ _ _ _ _ n (max n k) (le_max_left _ _) [] []
      z.2 _ _ _ _ h₁
    have hb := X.P.chosen_stable _ _ _ _ _ k (max n k) (le_max_right _ _) [] []
      z.2 _ _ _ _ h₄
    have hi : ∀ u, (X.stage u).val ≤ i.val → x u = y u :=
      fun u hu => X.earlier_eq j x y he u (by change (X.stage u).val ≤ l at hu; omega)
    obtain ⟨rfl,rfl⟩ := same_prior X z.1.1 z.1.2 i x y hi H L o p (raw X z y)
      (ht ▸ h₂) h₅ _ [] [] (by simp [completed]) z.2 ha hb
    have hv : X.answer x i.val = X.answer y i.val :=
      (blockAnswer_eq_iff X.stage X.u x y _).mpr fun u hu => hi u hu.le
    change arrival X z x (i.val+1) = arrival X z y (i.val+1)
    rw [h₃,h₆,hv]

end Opening
end ViewTest

end
end PaperMath.Bridge
