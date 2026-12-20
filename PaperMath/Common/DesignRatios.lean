module

public import PaperMath.Common.BridgeMain

/-! F.1, N.1–N.2. A candidate has its own expert record type. The constructor actual supplies the two witnesses in the original protocol classes. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees
variable {ι : Type*} [Fintype ι] {m : ℕ}

universe u v t
structure Candidate (ι : Type*) [Fintype ι] (m : ℕ) where
  ρ : Type*
  W : Workflow ι ρ m
  S : Classes ι
  prices : W.Matched
  regime : W.Regime
  policies : Workflow.Presented.{u,v,t,_,_} W S
  nonlinear : W.Initial
  fixed : W.Linear
  available : S = Bridge.classes W ∨
    (initialProfile nonlinear ∈ S.initial ∧ linearProfile fixed ∈ S.linear)

/-- A paper instance requires no presentation or strategy membership input. -/
def actual {ρ : Type*} (W : Workflow ι ρ m) (hp : W.Matched) (hr : W.Regime) : Candidate.{0,0,0,_,_} ι m where
  ρ := ρ
  W := W
  S := Bridge.classes W
  prices := hp
  regime := hr
  policies := Bridge.presented W
  nonlinear := (W.witnesses hp hr).choose
  fixed := (W.witnesses hp hr).choose_spec.choose
  available := Or.inl rfl

variable (D : Candidate ι m)

def common (E : Candidate ι m) : Prop :=
  D.W.stage = E.W.stage ∧ D.W.p = E.W.p ∧ D.W.w = E.W.w ∧
    D.W.γ = E.W.γ ∧ D.W.δ = E.W.δ

theorem instance_bounds :
    (small * D.W.γ * D.W.phi ≤ D.S.ad ∧ D.S.ad ≤ D.S.pre ∧
      D.S.pre ≤ D2.feeConstant * D.W.γ * D.W.phi) ∧
    (small * D.W.γ * D.W.psi ≤ D.S.lin ∧ D.S.lin ≤ D2.feeConstant * D.W.γ * D.W.psi) ∧
    D.S.pre ≤ D.S.lin :=
  by
    rcases D.available with h | ⟨h1,h2⟩
    · rw [h]
      exact Bridge.theorem_31 D.W D.prices D.regime
    · exact D.W.infima_comparison D.prices D.regime D.S D.policies D.nonlinear D.fixed h1 h2

theorem positive : 0 < D.S.ad ∧ 0 < D.S.pre ∧ 0 < D.S.lin := by
  obtain ⟨⟨hl,hi,_⟩,_,hj⟩ := instance_bounds D
  have h := (mul_pos (mul_pos small_pos D.W.γpos) D.W.phi_pos).trans_le hl
  exact ⟨h,h.trans_le hi,h.trans_le (hi.trans hj)⟩

def factor := D2.feeConstant / small
theorem factor_pos : 0 < factor := div_pos large_pos small_pos
theorem factor_ge : 1 ≤ factor := by norm_num [factor,D2.feeConstant,small]

theorem compare {x y t : ℝ} (hx : x ≤ D2.feeConstant * t) (hy : small * t ≤ y) :
    x ≤ factor * y := by
  refine hx.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy factor_pos.le))
  unfold factor
  have hs := small_pos
  field_simp

theorem access : D.S.pre ≤ factor * D.S.ad := by
  obtain ⟨⟨hl,_,hu⟩,_,_⟩ := instance_bounds D
  rw [mul_assoc] at hl hu
  exact compare hu hl

theorem ratios :
    (1 ≤ D.S.pre / D.S.ad ∧ D.S.pre / D.S.ad ≤ factor) ∧
    (1/factor * (D.S.lin/D.S.ad) ≤ D.S.lin/D.S.pre ∧
      D.S.lin/D.S.pre ≤ D.S.lin/D.S.ad) := by
  obtain ⟨ha,hb,hc⟩ := positive D
  have hi := (instance_bounds D).1.2.1
  have hk := factor_pos
  refine ⟨⟨(one_le_div ha).mpr hi,(div_le_iff₀ ha).mpr (access D)⟩,?_,
    div_le_div_of_nonneg_left hc.le ha hi⟩
  apply le_trans _ (div_le_div_of_nonneg_left hc.le hb (access D))
  exact le_of_eq (by field_simp)

open Filter in
theorem growing {I : ℕ → Type*} [∀ n, Fintype (I n)] {b : ℕ → ℕ}
    (seq : ∀ n, Candidate (I n) (b n))
    (h : Tendsto (fun n => (seq n).S.lin/(seq n).S.ad) atTop atTop) :
    Tendsto (fun n => (seq n).S.lin/(seq n).S.pre) atTop atTop :=
  tendsto_atTop_mono (fun n => (ratios (seq n)).2.1)
    (h.const_mul_atTop (one_div_pos.mpr factor_pos))

end
end PaperMath.Design
