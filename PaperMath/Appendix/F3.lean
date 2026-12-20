module

public import PaperMath.Common.CubicCheck

/-! Corollary F.3. Fee inequalities for every admissible ongoing
presentation and a single fixed linear scheme, with absolute constants. -/
@[expose] public section
namespace PaperMath.Cubic
noncomputable section
open Fees FixedLesson LinearStageExecution
open scoped Classical
variable {a : ℕ} {ι ρ : Type*} [Fintype ι]

def charge (a : ℕ) : ℝ := (s a:ℝ) + w a * ((2^34:ℝ) *
    (L a * (2 * (s a:ℝ)) + (R a:ℝ) * Real.log ((R a:ℝ)+1) + L a / (R a:ℝ)^2))

theorem one_le_s (a : ℕ) : 1 ≤ (s a:ℝ) := by
  exact_mod_cast (show 1 ≤ s a from s_pos a)

namespace Data
variable (D : Data a ι ρ)

theorem lower (f : Profile ι) (z : Bool) (T : D.job.Presentation f z) :
    D.job.γ * s a / (4 * Real.log 7) ≤ worst f := by
  have h := (T.C.appendix_B1 D.job.large D.job.wpos D.job.γpos T.budget
    D.job.δpos D.confidence T.reliable).2 D.matched.1
  rw [T.matrix_eq,T.stage_eq] at h
  rw [← D.split.1]
  exact h

theorem upper :
    charge a ≤ constant * D.job.γ * s a := by
  have hh := D.access.2.2
  rw [D.acq] at hh
  have h0 : 0 ≤ (s a:ℝ) := Nat.cast_nonneg _
  have hx := (absorb (R_pos a) D.job.wpos.le D.job.γpos.le D.matched.2 (one_le_s a) h0
      (show 0 ≤ 2 * (s a:ℝ) by positivity) (by linarith only [h0]) hh)
  rw [show D.job.γ = 1 from rfl,one_mul] at hx
  exact hx

variable (C : D.job.Lifts)

theorem appendix_F54 (P : D.job.Scheme (D.job.checkFamily C)) (x : ι → ZMod 2) :
    P.meanFee D.job.w D.job.γ x ≤ charge a := by
  have hc := D.charges C
  have hs := size_nonneg (D.job.checkFamily C)
  have hm : mass (D.job.checkFamily C) ≤ 2 * (s a:ℝ) := by
    rw [← cost_split] at hc
    linarith only [hc.2,hs]
  have ht := P.appendix_F29 (by rw [D.width]; exact R_pos a) D.job.wpos.le D.job.γ x
  rw [OneBlock.acq,D.width,show D.job.γ = 1 from rfl,one_mul] at ht
  exact ht.trans (add_le_add hc.1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (L_pos a).le) le_rfl) le_rfl)
      (by norm_num)) D.job.wpos.le))

theorem lesson :
    ∃ P : D.job.Scheme (D.job.checkFamily C), D.job.Performance P (s a) ∧
      (P.lesson.matrix.rank : ℝ) ≤ s a ∧
      ∀ x, P.meanFee D.job.w D.job.γ x ≤ charge a := by
  obtain ⟨P,hP⟩ := D.job.build_lesson (one_le_s a) D.access _ (D.job.checkFamily_legal C)
    ((D.charges C).2.trans (by linarith only [one_le_s a]))
  refine ⟨P,hP,?_,D.appendix_F54 C P⟩
  rw [hP.rank]
  exact (D.charges C).1

theorem infima (A : Classes ι) (ha : D.job.Presented A)
    (P : D.job.Scheme (D.job.checkFamily C)) (hp : D.job.schemeProfile P ∈ A.linear) :
    D.job.γ * (R a:ℝ)^((2:ℝ)/3) / (4 * Real.log 7) ≤ A.ad ∧
    A.ad ≤ A.pre ∧ A.pre ≤ A.lin ∧
    A.lin ≤ constant * D.job.γ * (R a:ℝ)^((2:ℝ)/3) := by
  rw [(powers a).2]
  have hl (f) (hf : f ∈ A.ongoing) : D.job.γ * s a / (4 * Real.log 7) ≤ worst f := by
    obtain ⟨T⟩ := ha.ongoing _ hf
    exact D.lower f _ T
  have hne : A.linear.Nonempty := ⟨_,hp⟩
  obtain ⟨h1,h2⟩ := A.equation_22 hl hne
  exact ⟨Fees.lower (hne.mono (A.linear_initial.trans A.initial_ongoing)) hl,h1,h2,
    (Fees.upper (fun f hf => hl f (A.initial_ongoing (A.linear_initial hf))) hp).trans
      (((worst_le _).mpr (fun x _ => D.appendix_F54 C P x)).trans D.upper)⟩

end Data

def phi (a : ℕ) := (s a:ℝ) + geometricF (⊤ : Submodule (ZMod 2) (Fin (h a) → ZMod 2))

open Filter Topology in
theorem asymptotic :
    Tendsto R atTop atTop ∧ Tendsto (fun a => L a / phi a) atTop (𝓝 0) ∧
    ∀ᶠ a in atTop, 4 < R a ∧ L a < phi a := by
  have hs : ∀ a, 10 ≤ a → (s a:ℝ) ≤ phi a :=
    fun _ _ => le_add_of_nonneg_right (geometricF_nonneg _)
  exact ⟨(outside _ hs).1,confidence_limit _ hs,(outside _ hs).2⟩

theorem appendix_F3 (D : Data a ι ρ) :
    let W := D.job
    W.Matched ∧ W.w * W.L = Real.log 2 ∧
    W.residual = (s a:ℝ) ∧ W.phi = phi a ∧ (s a:ℝ) ≤ W.phi ∧
    W.phi ≤ W.psi ∧ W.psi ≤ 2 * (s a:ℝ) ∧
    GeometricConfidenceBranch (Fintype.card ι) W.phi W.proposal W.residual W.L ∧
    (10 * ((R a:ℝ)^((1:ℝ)/3) * Real.log (R a)) ≤ W.L ∧
      W.L ≤ 12 * ((R a:ℝ)^((1:ℝ)/3) * Real.log (R a))) ∧
    (∀ f z, W.Presentation f z → W.γ * (R a:ℝ)^((2:ℝ)/3) / (4 * Real.log 7) ≤ worst f) ∧
    charge a ≤ constant * W.γ * (R a:ℝ)^((2:ℝ)/3) ∧
    ∃ (C : W.Lifts) (P : W.Scheme (W.checkFamily C)), W.Performance P (s a) ∧
      (P.lesson.matrix.rank : ℝ) ≤ s a ∧
      ∀ x, P.meanFee W.w W.γ x ≤ charge a := by
  obtain ⟨C⟩ := D.job.family_exists
  dsimp only
  rw [(powers a).2]
  exact ⟨D.matched,D.price,D.split.1,D.split.2.1,D.bounds.1,D.bounds.2.1,D.bounds.2.2,
    D.branch,theta_L D.high,D.lower,D.upper,C,D.lesson C⟩

end
end PaperMath.Cubic
