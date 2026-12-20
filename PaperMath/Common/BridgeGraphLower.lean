module

public import PaperMath.Common.BridgeGraphExactFee

/-! L.37 and L.40. Separate and combined lower terms at the actual infimum, with no optimal-policy assumption or upper price hypothesis. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Graph JIsolation
variable {n r g : ℕ} {W : Workflow (Fin r) (Fin n) 1}

theorem graph_nonempty (h : HighGirth W.M g) (he : W.δ ≤ 1/8) :
    (classes W).linear.Nonempty := by
  obtain ⟨_,P,_⟩ := boundary_basis h.2.1.1.1 h.2.1.2.2.2.2
  obtain ⟨_,S,_,ha⟩ := good_sketch h W.noise W.δpos he P
  obtain ⟨A,_,_,hf,_⟩ := equation_L34 h he S.independent S.legal S.distance ha
  exact ⟨_,(Limited.forget W _).2.2 hf⟩

theorem equation_L37 (h : HighGirth W.M g) (he : W.δ ≤ 1/8)
    (hp : W.γ/2 ≤ W.w*W.L) :
    let S := classes W
    W.w*W.L/(2*Real.log 7) * mass W.M ≤ S.ad ∧
    W.γ * mass W.M / (4*Real.log 7) ≤ S.ad ∧
    W.γ * acquisition r W.L / 576 ≤ S.ad ∧
    W.γ * (mass W.M + acquisition r W.L) / 584 ≤ S.ad ∧
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin := by
  let S := classes W
  obtain ⟨f,hf⟩ := graph_nonempty h he
  have ho : S.ongoing.Nonempty := ⟨f,S.initial_ongoing (S.linear_initial hf)⟩
  have hk (u) (hu : u ∈ S.ongoing) :
      W.w*W.L/(2*Real.log 7) * mass W.M ≤ worst u :=
    (kernel_price ((presented W).ongoing u hu).some he hp).2
  have h1 : W.w*W.L/(2*Real.log 7) * mass W.M ≤ S.ad := lower ho hk
  have h2 := (kernel_price ((presented W).ongoing f (S.initial_ongoing (S.linear_initial hf))).some
    he hp).1.trans h1
  refine ⟨h1,h2,lower ho ?_,lower ho ?_,S.equation_22 hk ⟨f,hf⟩⟩
  · intro u hu
    linarith only [(two_lower_bounds h he hp ((presented W).ongoing u hu).some).2]
  · intro u hu
    obtain ⟨ha,hb⟩ := two_lower_bounds h he hp ((presented W).ongoing u hu).some
    linarith only [ha,hb]

end
end PaperMath.Bridge
