module

public import PaperMath.Common.AcquisitionReplay
public import PaperMath.Common.AcquisitionCode
public import PaperMath.Common.StageFee

/-! Use the actual, untruncated tape law. All finite worlds share an
almost-sure set of valid ledgers. The auxiliary code is chosen pointwise,
so no measurability of the choice function is needed. -/
@[expose] public section
namespace PaperMath.Observation.Experiment.Ledger
noncomputable section
open MeasureTheory Transcript Transcript.Protocol
open scoped Classical
variable {ι ρ A E : Type*} [Fintype ι] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
    {X : Experiment ι ρ A E m} (C : X.Ledger)

def count (x : ι → ZMod 2) (z : Sample A E ι) :=
  (C.paid x z:ℝ) + ∑ i, (C.queries x z i:ℝ)

theorem count_eq (x : ι → ZMod 2) (z : Sample A E ι) :
    C.count x z = ((C.paid x z + (C.reads x z).length:ℕ):ℝ) := by
  rw [count,Nat.cast_add]
  exact congrArg (_ + ·) (sum_queries _)

theorem decoded (x : ι → ZMod 2) :
    ∀ᵐ z ∂X.μ, ∃ (bits : List Bool) (n : ℕ), z ∈ X.G x (m-1) →
      (bits.length:ℝ) = C.count x z ∧
      ∀ N ≥ n, ∀ k, k ≤ m-1 → X.P.replay z.1.1 k N [] [] bits = some (X.answer x k) := by
  filter_upwards [C.records x] with z hz
  by_cases hg : z ∈ X.G x (m-1)
  · obtain ⟨n,H,o,htr,_⟩ := X.P.successTrace_witness _ _ _ _ z hg
    obtain ⟨ho,hc⟩ := (hz _ le_rfl n H o htr).2 rfl
    obtain ⟨bits,hb,hd⟩ := X.P.appendix_H4 z.1.1 (X.M.mulVec x) z.1.2 (X.answer x)
      (m-1) n [] [] z.2 (observedBits x) H o (Nat.zero_le _) htr
    refine ⟨bits,n,fun _ => ⟨?_,fun N hN k hk => hd N hN k (Nat.zero_le _) hk⟩⟩
    rw [paid_length,paid_length,ho,hc] at hb
    simp only [paidLength,List.countP_nil,List.length_nil,zero_add] at hb
    rw [C.count_eq,hb]
  · exact ⟨[],0,fun h => (hg h).elim⟩

theorem pointwise :
    ∀ᵐ z ∂X.μ, (∑ x, ((Fintype.card ι:ℝ)+1) *
        (X.G x (m-1)).indicator (fun _ => (1:ℝ)) z) ≤
      2 * (∑ x, C.count x z) + 2 * Fintype.card (ι → ZMod 2) := by
  filter_upwards [ae_all_iff.mpr C.decoded] with z hz
  choose w n hw using hz
  have hi : Set.InjOn w {x | z ∈ X.G x (m-1)} := by
    intro x hx y hy he
    funext i
    let k := (X.stage i).val
    have hk : k ≤ m-1 := by have := (X.stage i).isLt; unfold k; omega
    have h1 := (hw x hx).2 (max (n x) (n y)) (le_max_left _ _) k hk
    have h2 := (hw y hy).2 (max (n x) (n y)) (le_max_right _ _) k hk
    rw [he] at h1
    exact (blockAnswer_eq_iff X.stage X.u x y k).mp
      (Option.some.inj (h1.symm.trans h2)) i rfl
  have hs : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun,ZMod.card]
  simp only [Set.indicator]
  exact Acquisition.charge _ _ (fun x => by rw [count_eq]; positivity) hs w hi
    (fun x hx => (hw x hx).1)

end
end PaperMath.Observation.Experiment.Ledger
