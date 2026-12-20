module

public import PaperMath.Common.BridgeLinear
public import PaperMath.Common.BridgeModel

/-! A successful stage is the only branch on which further observations are made. Bounds on such continuations compose without conditioning the fresh response noise. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Fees
variable {ι κ α β : Type*}

def calls {α : Type*} (_ : α) (n : ℕ) : ℝ := n

def wrong (a b : α) (_ : ℕ) : ℝ := if b = a then 0 else 1

def Performs (P : Program ι α) (p : ι → ℝ) (x : ι → Bool) (a : α) (ε c : ℝ) : Prop :=
  P.eval p x (wrong a) ≤ ε ∧ P.eval p x calls ≤ c

def Bounds (Q : Mix (Script κ β)) (p : κ → ℝ) (x : κ → Bool)
    (truth : ℕ → β) (j : ℕ) (ε c : ℝ) : Prop :=
  Q.avg (fun q => q.avg p x truth j Strategy.failure) ≤ ε ∧
  Q.avg (fun q => q.avg p x truth j calls) ≤ c

theorem shift (Q : Mix (Script κ β)) (p : κ → ℝ) (x : κ → Bool)
    (truth : ℕ → β) (j n : ℕ) :
    Q.avg (fun q => q.avg p x truth j (fun b d => calls b (d+n))) =
      (n:ℝ) + Q.avg (fun q => q.avg p x truth j calls) := by
  have h : (fun (b : Bool) d => calls b (d+n)) =
      (fun b d => (n:ℝ) + 1 * calls b d) := by
    funext b d
    simp [calls,add_comm]
  rw [h]
  simp only [Script.avg_linear]
  simp only [one_mul,Mix.avg_add,Mix.avg_const]

theorem extend [Fintype α] (loc : ι → κ) (P : Program ι α) (G : α → Mix (Script κ β))
    {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) (x : κ → Bool)
    (truth : ℕ → β) (j : ℕ) (a : α) {ε c η d : ℝ}
    (hP : Performs P (p ∘ loc) (x ∘ loc) a ε c)
    (hG : ∀ v, Bounds (G v) p x truth j (wrong a v 0 + η) d) :
    Bounds (P.liftStage loc G) p x truth j (ε + η) (c + d) := by
  constructor
  · rw [Program.stage_avg]
    refine le_trans ?_ ((show P.eval (p ∘ loc) (x ∘ loc)
      (fun v n => wrong a v n + η) ≤ ε + η by
        rw [Program.eval_add _ _ _ (wrong a) (fun _ _ => η),Program.eval_const]
        exact add_le_add_left hP.1 _))
    exact P.eval_mono (fun i => hp (loc i)) (fun i => hu (loc i)) _ fun v _ => (hG v).1
  · rw [Program.stage_avg]
    refine le_trans ?_ ((show P.eval (p ∘ loc) (x ∘ loc)
      (fun v n => calls v n + d) ≤ c + d by
        rw [Program.eval_add _ _ _ calls (fun _ _ => d),Program.eval_const]
        exact add_le_add_left hP.2 _))
    apply P.eval_mono (fun i => hp (loc i)) (fun i => hu (loc i))
    intro v n
    rw [shift]
    exact add_le_add_right (hG v).2 _

theorem last_bound (p : κ → ℝ) (x : κ → Bool) (truth : ℕ → β) (j : ℕ)
    (a v : α) (b : β) (he : b = truth j ↔ v = a) :
    Bounds (Mix.fixed (.last b)) p x truth j (wrong a v 0 + 0) 0 := by
  simp [Bounds,Mix.avg_fixed,Script.avg,Strategy.failure,wrong,he,calls]

theorem step_bound (Q : Mix (Script κ β)) (p : κ → ℝ) (x : κ → Bool)
    (truth : ℕ → β) (j : ℕ) (a v : α) (b : β) (he : b = truth j ↔ v = a)
    {η d : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d)
    (h : v = a → Bounds Q p x truth (j+1) η d) :
    Bounds (Q.map (.step b ·)) p x truth j (wrong a v 0 + η) d := by
  by_cases hv : v = a
  · simpa only [Bounds,Mix.avg_map,Script.avg,ite_eq_left (he.mpr hv),wrong,
      ite_eq_left hv,zero_add] using h hv
  · have hb := mt he.mp hv
    simp only [Bounds,Mix.avg_map,Script.avg,ite_eq_right hb,Strategy.failure,Bool.false_eq_true,
      ite_false,Mix.avg_const,wrong,ite_eq_right hv,calls,Nat.cast_zero]
    exact ⟨by linarith,hd⟩

theorem avg_fee {ι ρ M : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
    (P : Strategy W M) (b : Bool) (x : ι → ZMod 2) :
    P.fees x b = W.γ * P.width + W.w * P.avg b x calls := by
  change P.avg b x (fun a n => W.γ * P.width + W.w * calls a n) = _
  simp only [Strategy.avg,Script.avg_linear,Mix.avg_add,Mix.avg_const,Mix.avg_left]

end
end PaperMath.Bridge
