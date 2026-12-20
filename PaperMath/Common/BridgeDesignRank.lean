module

public import PaperMath.Common.BridgeDesign
public import PaperMath.Common.BridgeDesignStage

/-! N.3. Dimension loss relative to a complete record at the very same public parameters, with exact monotonicity in all three classes. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Design FixedLesson
variable {ι ρ κ : Type*} [Fintype ι] {m : ℕ}

/-- Replacing a record by a complete record preserves or decreases every
fee. The dimension budget bounds the loss in the reverse direction. -/
theorem rank_N3 [Fintype ρ] [Fintype κ] (W : Workflow ι ρ m)
    (N : Matrix κ ι (ZMod 2)) (hn : rowSpace N = ⊤)
    (hp : W.Matched) (hr : W.Regime) (ht : (Recode.replace W N).Regime)
    {k : ℝ} (hk : 0 ≤ k) (hd : W.d ≤ k * completeSum W.stage) :
    let V := Recode.replace W N
    let S := classes W
    let T := classes V
    V.phi ≤ W.phi ∧ W.phi ≤ W.d + V.phi ∧
    T.ad ≤ S.ad ∧ T.pre ≤ S.pre ∧ T.lin ≤ S.lin ∧
    S.pre ≤ factor * (k+1) * T.ad ∧ S.lin ≤ factor * (128 * (3*k+4)) * T.lin := by
  intro V S T
  have hφ : V.phi = completeSum W.stage := complete_eq N W.stage hn
  obtain ⟨ha,hb⟩ := envelope W.M W.stage
  have hrec : Recode.supports S T := Recode.better W N (by rw [hn]; exact le_top)
  obtain ⟨f,hf,_⟩ := (witnesses W hp hr).2
  have hl : S.linear.Nonempty := ⟨f,hf⟩
  have hi := hl.mono S.linear_initial
  have hlow (g) (hg : g ∈ T.ongoing) : small * V.γ * V.phi ≤ worst g := by
    obtain ⟨P⟩ := (presented V).ongoing _ hg
    exact P.lower hp.1 ht
  let D := Design.actual W hp hr
  let E := Design.actual V hp ht
  let _ : Fintype D.ρ := ‹Fintype ρ›
  let _ : Fintype E.ρ := ‹Fintype κ›
  have hu := rank_loss D E ⟨rfl,rfl,rfl,rfl,rfl⟩ hn hk hd
  refine ⟨hφ.trans_le ha,?_,inclusion hlow (hi.mono S.initial_ongoing) hrec.1,
    inclusion (fun g hg => hlow g (T.initial_ongoing hg)) hi hrec.2.1,
    inclusion (fun g hg => hlow g (T.initial_ongoing (T.linear_initial hg))) hl hrec.2.2,hu.2⟩
  rw [hφ]
  exact hb

end
end PaperMath.Bridge
