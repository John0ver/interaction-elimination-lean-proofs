module

public import PaperMath.Common.RelativeExecution
public import PaperMath.Common.BCHSeparation

/-! F.20–F.23. Lower bounds apply to each transcript and the upper bound uses the specified matrices. Infima are over presented classes containing the constructed profile. -/
@[expose] public section
namespace PaperMath.Relative
noncomputable section
open scoped Classical
open Masked BCH Fees FixedLesson
variable {m r : ℕ}

variable (m : ℕ) (hr : 16 ≤ r+1)

theorem interactive (f : Profile (World m r)) (b : Bool)
    (T : (job m hr).Presentation f b) :
    small * (((m+1:ℕ):ℝ) * Real.sqrt (r+1:ℕ) / 4) ≤
      small * (job m hr).phi ∧ small * (job m hr).phi ≤ worst f := by
  refine ⟨mul_le_mul_of_nonneg_left (phi_lower m hr) small_pos.le,?_⟩
  have h := T.lower (matched_job m hr).1 (regime m hr)
  rw [show (job m hr).γ = 1 from rfl,mul_one] at h
  exact h

theorem linear (f : Profile (World m r)) (b : Bool)
    (T : (job m hr).LinearPresentation f b) :
    (job m hr).uSum / 1024 ≤ worst f := by
  have h := T.U_lower (matched_job m hr).1 (access m hr).1
  rw [show (job m hr).γ = 1 from rfl,one_mul] at h
  exact h

variable (C : Code r) (B : Code (r+1))

theorem direct :
    let W := job m hr
    ∃ P : W.Scheme (V C B m),
      P.lesson = lesson C B m ∧ W.Performance P (2 * W.uSum) ∧
      worst (W.schemeProfile P) ≤ 2 * constant * W.uSum ∧
      ∀ f b, W.LinearPresentation f b →
        worst (W.schemeProfile P) ≤ 2048 * constant * worst f := by
  let W := job m hr
  obtain ⟨P,he,hp⟩ := execution m hr C B
  have hu := Workflow.Performance.worst_le W hp
  rw [show W.γ = 1 from rfl,mul_one] at hu
  refine ⟨P,he,hp,hu.trans_eq (by ring),?_⟩
  intro f b T
  have hl : W.uSum / 1024 ≤ worst f := linear m hr f b T
  linarith only [hu,mul_le_mul_of_nonneg_left hl constant_pos.le]

theorem infima (S : Classes (World m r)) (hs : (job m hr).Presented S)
    (P : (job m hr).Scheme (V C B m))
    (hp : (job m hr).Performance P (2 * (job m hr).uSum))
    (hm : (job m hr).schemeProfile P ∈ S.linear) :
    let W := job m hr
    small * (((m+1:ℕ):ℝ) * Real.sqrt (r+1:ℕ) / 4) ≤ small * W.phi ∧
    small * W.phi ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧
    W.uSum / 1024 ≤ S.lin ∧ S.lin ≤ 2 * constant * W.uSum := by
  let W := job m hr
  have ha (f) (hf : f ∈ S.ongoing) : small * W.phi ≤ worst f := by
    obtain ⟨T⟩ := hs.ongoing f hf
    exact (interactive m hr f _ T).2
  have hl (f) (hf : f ∈ S.linear) : W.uSum / 1024 ≤ worst f := by
    obtain ⟨T⟩ := hs.linear f hf
    exact linear m hr f _ T
  have hne : S.linear.Nonempty := ⟨_,hm⟩
  obtain ⟨h1,h2⟩ := S.equation_22 ha hne
  have hu := Workflow.Performance.worst_le W hp
  rw [show W.γ = 1 from rfl,mul_one] at hu
  exact ⟨mul_le_mul_of_nonneg_left (phi_lower m hr) small_pos.le,
    lower (hne.mono (S.linear_initial.trans S.initial_ongoing)) ha,h1,h2,
    lower hne hl,(upper hl hm).trans (hu.trans_eq (by ring))⟩

end
end PaperMath.Relative
