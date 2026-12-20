module

public import PaperMath.Common.BridgeDesignStage
public import PaperMath.Appendix.NPad

/-! N.2. The two incomparable records in actual matched-price workflows of every width at least sixteen. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design CrossStageWitness


namespace Padded

variable {k : ℕ}

def partition (k : ℕ) : Fin 3 ⊕ Fin k → Fin 3 :=
  Sum.elim (fun i => (maskedStage i).castSucc) (fun _ => 2)

def masked (hk : 13 ≤ k) : Workflow (Fin 3 ⊕ Fin k) (Fin 2) 3 where
  M := pad maskedMatrix (Fin k)
  stage := partition k
  nonempty j := by
    apply Fintype.card_pos_iff.mpr
    fin_cases j
    · exact ⟨⟨.inl 0,rfl⟩⟩
    · exact ⟨⟨.inl 1,rfl⟩⟩
    · exact ⟨⟨.inr ⟨0,by omega⟩,rfl⟩⟩
  large := (large_instance k hk).1
  p _ := 1/4
  noise _ := by norm_num
  δ := 1/2^(2*(3+k))
  δpos := by positivity
  w := 1
  wpos := by norm_num
  γ := 2*(3+(k:ℝ))
  γpos := by positivity

def direct (hk : 13 ≤ k) :=
  Recode.replace (masked hk) (pad directMatrix (Fin k))

theorem parameters (hk : 13 ≤ k) :
    (masked hk).Matched ∧ (masked hk).Regime ∧ (masked hk).δ < 1 := by
  have he : (masked hk).L = 2 * (3+(k:ℝ)) * Real.log 2 := by
    change Real.log (1 / (1 / (2:ℝ)^(2*(3+k)))) = _
    rw [one_div_one_div,Real.log_pow]
    push_cast
    rfl
  have h1 : (3+(k:ℝ)) ≤ (masked hk).L := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left two_thirds_lt_log_two.le
      (by positivity : (0:ℝ) ≤ 3+k)]
  have h2 : (masked hk).L ≤ 2*(3+(k:ℝ)) := by
    rw [he]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  refine ⟨?_,Or.inr ?_,?_⟩
  · change 2*(3+(k:ℝ))/2 ≤ 1 * (masked hk).L ∧ 1 * (masked hk).L ≤ 2*(2*(3+(k:ℝ)))
    constructor <;> linarith
  · apply geometricConfidence_of_length _ _ (masked hk).nonempty (masked hk).large
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using h1
  · change 1 / (2:ℝ)^(2*(3+k)) < 1
    exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))

theorem incomparable_N4 (hk : 13 ≤ k) :
    let W := masked hk
    let V := direct hk
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x, f (W.M.mulVec x) = V.M.mulVec x) ∧
    (¬ ∃ f : BinaryWord 2 → BinaryWord 2, ∀ x, f (V.M.mulVec x) = W.M.mulVec x) ∧
    (∀ j, Design.stages W.M W.stage j = Design.stages V.M V.stage j) ∧
    W.Matched ∧ W.Regime ∧ V.Matched ∧ V.Regime ∧
    comparable (classes W).ad (classes V).ad ∧ comparable (classes W).pre (classes V).pre ∧
    comparable (classes W).lin (classes V).lin := by
  intro W V
  have hs : ∀ j, Design.stages W.M W.stage j = Design.stages V.M V.stage j :=
    padded_equivalence (partition k) (fun _ => rfl)
  obtain ⟨hp,hr,_⟩ := parameters hk
  obtain ⟨_,_,_,h1,h2,h3⟩ := Recode.information_N4 W V.M hs
  obtain ⟨_,ha,hb⟩ := large_instance k hk
  exact ⟨ha,hb,hs,hp,hr,h2.mp hp,h1.mp hr,h3 hp hr⟩

end Padded

end
end PaperMath.Bridge
