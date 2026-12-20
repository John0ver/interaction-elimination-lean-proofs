module

public import PaperMath.Common.RankLesson

/-! J.4. The rank label is sent once. Both original private tapes
are retained. The transducer uses private memory for the entire
virtual paid history, including expert and agent messages. -/
@[expose] public section
namespace PaperMath.Observation.Experiment
noncomputable section
open RankLesson Solo Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ A E 1) (L : Label X.M)

def teach (s : Fin X.M.rank → ZMod 2) := localRule X.P (L.D.mulVec s)

theorem teach_local (s : Fin X.M.rank → ZMod 2) (z : A × E) (H : Public ι)
    (o : List (ι × Bool)) (i : ι) (h : X.teach L s z H o = .ask i) :
    (X.stage i).val = completed H :=
  X.localQueries H i (legal _ _ z H o i h)

theorem teach_tree (x : ι → ZMod 2) (z : A × E) (n : ℕ) (H : Public ι)
    (o : List (ι × Bool)) :
    run (X.teach L (L.encode (X.M.mulVec x))) z (X.answer x) 0 n H o =
      X.P.actualTrace z.1 (X.M.mulVec x) z.2 (X.answer x) 0 n H o := by
  rw [teach,Solo.identical,L.decoded]

theorem teach_trace (x : ι → ZMod 2) (z : Sample A E ι) (n : ℕ) :
    (run (X.teach L (L.encode (X.M.mulVec x))) z.1 (X.answer x) 0 n [] []).evaluate
      (observedBits x) z.2 =
    X.P.finiteTrace z.1.1 (X.M.mulVec x) z.1.2 (X.answer x) 0 n z.2 (observedBits x) := by
  rw [X.teach_tree L]
  rfl

theorem teach_success (x : ι → ZMod 2) :
    {z : Sample A E ι | ∃ n H o,
      (run (X.teach L (L.encode (X.M.mulVec x))) z.1 (X.answer x) 0 n [] []).evaluate
        (observedBits x) z.2 = some (.chosen (X.answer x 0) H o)} = X.G x 0 := by
  ext z
  constructor
  · rintro ⟨n,H,o,h⟩
    rw [X.teach_trace L] at h
    refine ⟨n,?_⟩
    rw [← X.P.finiteTrace_erase,h]
    rfl
  · intro hz
    obtain ⟨n,H,o,h,_⟩ := X.P.successTrace_witness _ _ _ _ z hz
    exact ⟨n,H,o,(X.teach_trace L x z n).trans h⟩

theorem rank_cover :
    X.Cover (fun _ => True)
      (fun e (s : Fin X.M.rank → ZMod 2) => X.P.expertBit (L.D.mulVec s) e) := by
  intro x e H _
  exact ⟨L.encode (X.M.mulVec x),fun K _ => congrArg (fun u => X.P.expertBit u e K) (L.decoded x)⟩

namespace Ledger
variable {X} (C : X.Ledger) {δ : ℝ}

theorem rank_success [Finite ρ] (hr : 0 < (Fintype.card ι:ℝ)) (he : δ ≤ 1/8)
    (hrisk : X.Reliable δ) (hq : C.FiniteReads) :
    3/4 ≤ (2:ℝ)^X.M.rank * Advice.envelope (Fintype.card ι)
      (Advice.cut C.uniformReads) := by
  obtain ⟨Q⟩ := exists_label X.M
  have h := C.covered_success hr he hrisk (X.rank_cover Q) (d := 0) le_rfl
    (fun _ => Or.inl trivial) (.inl rfl) hq (by norm_num)
  simpa only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using h

theorem appendix_J44 [Finite ρ] (hR : 16 ≤ Fintype.card ι) (he : δ ≤ 1/8)
    (hrisk : X.Reliable δ) (hq : C.FiniteReads) :
    Advice.target (Fintype.card ι) X.M.rank ≤ 16*C.uniformReads+1 := by
  have hr : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by omega)
  exact Advice.tradeoff hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) X.M.rank])
    (Advice.cut_upper C.uniformReads_nonneg) (C.rank_success hr he hrisk hq)

end Ledger
end
end PaperMath.Observation.Experiment
