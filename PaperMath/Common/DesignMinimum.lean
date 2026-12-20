module

public import PaperMath.Common.DesignRatios

/-! F.1 and N.2. Take minima across a nonempty finite set of public choices after taking the worst fee of each protocol. The selected procedure is tied to one matrix, independently of the world. -/
@[expose] public section
namespace PaperMath.Design
noncomputable section
open scoped Classical
open Fees
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] {m : ℕ}

def best (f : κ → ℝ) := Finset.univ.inf' Finset.univ_nonempty f

theorem best_le (f : κ → ℝ) (i : κ) : best f ≤ f i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_best {f : κ → ℝ} {x : ℝ} (h : ∀ i, x ≤ f i) : x ≤ best f :=
  Finset.le_inf' _ _ (fun i _ => h i)

theorem selected (f : κ → ℝ) : ∃ i, f i = best f := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨i,hi.symm⟩

variable (D : κ → Candidate ι m)
  (hs : ∀ i j, common (D i) (D j))

include hs
theorem finite_design (k : κ) :
    let γ := (D k).W.γ
    let Φ := best (fun i => (D i).W.phi)
    let Ψ := best (fun i => (D i).W.psi)
    let ad := best (fun i => (D i).S.ad)
    let pre := best (fun i => (D i).S.pre)
    let lin := best (fun i => (D i).S.lin)
    (small * γ * Φ ≤ ad ∧ ad ≤ pre ∧ pre ≤ D2.feeConstant * γ * Φ) ∧
    (small * γ * Ψ ≤ lin ∧ lin ≤ D2.feeConstant * γ * Ψ) ∧ pre ≤ lin := by
  have he (i) := (hs i k).2.2.2.1
  have hn := mul_nonneg small_pos.le (D k).W.γpos.le
  obtain ⟨i,hi⟩ := selected (fun i => (D i).W.phi)
  obtain ⟨j,hj⟩ := selected (fun j => (D j).W.psi)
  dsimp only
  refine ⟨⟨le_best (fun a => ?_),le_best (fun a => ?_),?_⟩,
    ⟨le_best (fun a => ?_),?_⟩, le_best (fun a => ?_)⟩
  · have h := (instance_bounds (D a)).1.1
    rw [he a] at h
    exact (mul_le_mul_of_nonneg_left (best_le (fun i => (D i).W.phi) a) hn).trans h
  · exact (best_le _ a).trans (instance_bounds (D a)).1.2.1
  · have h := (instance_bounds (D i)).1.2.2
    rw [he i,hi] at h
    exact (best_le _ i).trans h
  · have h := (instance_bounds (D a)).2.1.1
    rw [he a] at h
    exact (mul_le_mul_of_nonneg_left (best_le (fun i => (D i).W.psi) a) hn).trans h
  · have h := (instance_bounds (D j)).2.1.2
    rw [he j,hj] at h
    exact (best_le _ j).trans h
  · exact (best_le _ a).trans (instance_bounds (D a)).2.2

theorem select_before_truth (k : κ) :
    let γ := (D k).W.γ
    let Φ := best (fun i => (D i).W.phi)
    let Ψ := best (fun i => (D i).W.psi)
    (∃ i, (D i).W.phi = Φ ∧
      worst (initialProfile (D i).nonlinear) ≤ D2.feeConstant * γ * Φ) ∧
    (∃ j, (D j).W.psi = Ψ ∧
      worst (linearProfile (D j).fixed) ≤ D2.feeConstant * γ * Ψ) := by
  have he (i) := (hs i k).2.2.2.1
  obtain ⟨i,hi⟩ := selected (fun i => (D i).W.phi)
  obtain ⟨j,hj⟩ := selected (fun j => (D j).W.psi)
  refine ⟨⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
  · have h : worst (initialProfile (D i).nonlinear) ≤
        D2.feeConstant * (D i).W.γ * (D i).W.phi := initial_worst _
    exact h.trans_eq (by rw [he i,hi])
  · have h : worst (linearProfile (D j).fixed) ≤
        D2.feeConstant * (D j).W.γ * (D j).W.psi := linear_worst _
    exact h.trans_eq (by rw [he j,hj])

end
end PaperMath.Design
