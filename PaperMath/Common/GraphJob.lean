module

public import PaperMath.Common.GraphGeometry
public import PaperMath.Common.GraphPrices
public import PaperMath.Common.OneBlock
public import PaperMath.Common.FixedPerformance

/-! L.14–L.16. One block with the actual binary incidence record and the matched dyadic prices. The residual lower bound uses the ongoing transcript inequality, not a bound on the fee of the constructed lesson. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution
variable {g : ℕ} {γ : ℝ}

abbrev stage (r : ℕ) : Fin r → Fin 1 := fun _ => 0

def single (D : Mat n r) (hr : 16 ≤ r) (hγ : 0 < γ) : Workflow (Fin r) (Fin n) 1 where
  M := D
  stage := stage r
  nonempty j := by rw [OneBlock.width,Fintype.card_fin]; omega
  large := by rw [Fintype.card_fin]; exact hr
  p _ := 1/4
  noise _ := by norm_num
  δ := risk r
  δpos := risk_pos _
  w := γ * price r
  wpos := mul_pos hγ (price_pos (by omega))
  γ := γ
  γpos := hγ

theorem HighGirth.large (h : HighGirth D g) : 16 ≤ r := (by decide : 16 ≤ 2^32).trans h.wide

theorem HighGirth.unit_mass (h : HighGirth D g) :
    unitCost r / 20 ≤ Graph.mass D ∧ Graph.mass D ≤ 32*unitCost r := by
  unfold unitCost
  constructor
  · exact le_trans (le_of_eq (by ring)) h.mass_lower
  · rw [← mul_div_assoc]
    exact h.mass_upper

theorem HighGirth.proposal (h : HighGirth D g) :
    (r:ℝ)*Real.log ((r:ℝ)+1) ≤ 16 * L r * geometricF (rowSpace D) := by
  have hp := BCH.ell_pos h.pos
  have h1 := h.mass_lower.trans h.geometry.1
  have h2 := (div_le_iff₀ (by positivity)).mp h1
  have h3 : 0 ≤ geometricF (rowSpace D) := (by positivity : 0 ≤ (r:ℝ)/(20*BCH.ell r)).trans h1
  exact proposal_bound h3 (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (BCH.ell r)) h3])

theorem HighGirth.branch (h : HighGirth D g) (hγ : 0 < γ) :
    let W := single D h.large hγ
    GeometricConfidenceBranch r W.phi W.proposal W.residual W.L := by
  have hp : 0 < geometricF (rowSpace D) := zero_lt_one.trans_le
    (one_le_geometricF _ (by rw [Fintype.card_fin]; exact h.pos))
  obtain ⟨_,h1,h2,h3⟩ := h.geometry
  change GeometricConfidenceBranch r (workflowPhi D (stage r)) (RankSums.P (stageWidth (stage r)))
    (workflowTker D (stage r)) (L r)
  rw [OneBlock.phi,OneBlock.tker,row_mass,OneBlock.acq,Fintype.card_fin]
  refine ⟨max_le (L_log h.pos) ?_,by linarith [L_pos h.pos]⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [h.proposal]

theorem HighGirth.regime (h : HighGirth D g) (hγ : 0 < γ) : (single D h.large hγ).Regime := by
  apply Or.inr
  rw [Fintype.card_fin]
  exact h.branch hγ

theorem HighGirth.access (h : HighGirth D g) (hγ : 0 < γ) :
    (single D h.large hγ).Access (16*unitCost r) := by
  apply Workflow.access_of_regime (single D h.large hγ) (matched h.pos hγ) (h.regime hγ)
  change workflowG D (stage r) ≤ _
  rw [OneBlock.psi]
  obtain ⟨_,_,h2,h3⟩ := h.geometry
  linarith [h.unit_mass.2]

theorem transcript_lower {ι ρ : Type} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
    {f : Profile ι} {b : Bool} (P : W.Presentation f b)
    (hL : Real.log ((Fintype.card ι:ℝ)+1) ≤ W.L) :
    W.w * W.L / (2*Real.log 7) * W.residual ≤ worst f := by
  have hl := (P.C.appendix_B1 W.large W.wpos W.γpos P.budget W.δpos hL P.reliable).1
  rw [P.matrix_eq,P.stage_eq] at hl
  exact hl

theorem HighGirth.lower (h : HighGirth D g) (hγ : 0 < γ)
    (f : Profile (Fin r)) (b : Bool) (T : (single D h.large hγ).Presentation f b) :
    γ * Real.log 2 / (40 * Real.log 7) * unitCost r ≤
        γ * Real.log 2 / (2 * Real.log 7) * Graph.mass D ∧
    γ * Real.log 2 / (2 * Real.log 7) * Graph.mass D ≤ worst f := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  constructor
  · have hp : 0 ≤ γ * Real.log 2 / (2 * Real.log 7) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left h.unit_mass.1 hp)
    exact le_of_eq (by ring)
  · have ht := transcript_lower T (by rw [Fintype.card_fin]; exact L_log h.pos)
    change γ * price r * L r / (2*Real.log 7) * workflowTker D (stage r) ≤ worst f at ht
    rwa [OneBlock.tker,row_mass,mul_assoc γ,price_eq h.pos] at ht

end
end PaperMath.Graph
