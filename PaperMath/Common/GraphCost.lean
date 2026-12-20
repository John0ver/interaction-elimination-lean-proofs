module

public import PaperMath.Common.GraphJob

/-! Comparison of the three fees from an arbitrary ongoing lower bound and one legal fixed-linear witness. The hypotheses for passing to profile infima are explicit. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


open Fees FixedLesson LinearStageExecution
variable {γ : ℝ}

def charge (R : ℕ) (γ b M P : ℝ) :=
  γ * b + γ * price R * ((2^34:ℝ) * (L R * M + P + L R / (R:ℝ)^2))

def lowerCoeff : ℝ := Real.log 2 / (80 * Real.log 7)
def upperCoeff : ℝ := 16 * FixedLesson.constant

theorem coeff_pos : 0 < lowerCoeff ∧ 0 < upperCoeff := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have := FixedLesson.constant_pos
  unfold lowerCoeff upperCoeff
  constructor <;> positivity

theorem charge_bound {b M P T : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (ht : 1 ≤ T) (hc : b+M ≤ 4*(16*T)) (hp : P ≤ 64 * L r * (16*T)) :
    charge r γ b M P ≤ upperCoeff * γ * T := by
  have hw := mul_pos hγ (price_pos hr)
  apply le_trans (FixedLesson.absorb hr hw.le hγ.le (matched hr hγ).2
    (by linarith : 1 ≤ 16*T) hb hM hc hp)
  exact le_of_eq (by unfold upperCoeff; ring)

theorem infimum_bounds {ι : Type} [Fintype ι] {a b : ℝ} {f : Profile ι}
    (S : Classes ι) (hl : ∀ q ∈ S.ongoing, a ≤ worst q) (hf : f ∈ S.linear)
    (hu : worst f ≤ b) : a ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ S.lin ∧ S.lin ≤ b := by
  obtain ⟨h1,h2⟩ := S.equation_22 hl ⟨f,hf⟩
  exact ⟨Fees.lower ⟨f,S.initial_ongoing (S.linear_initial hf)⟩ hl,h1,h2,
    (Fees.upper (fun q hq => hl q (S.initial_ongoing (S.linear_initial hq))) hf).trans hu⟩

theorem compare_units {T X : ℝ} (hγ : 0 < γ) (hl : T ≤ X) (hu : X ≤ 2*T) :
    lowerCoeff*γ*X ≤ γ * Real.log 2 / (40 * Real.log 7) * T ∧
    upperCoeff*γ*T ≤ upperCoeff*γ*X := by
  obtain ⟨ha,hb⟩ := coeff_pos
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left hu (mul_nonneg ha.le hγ.le))
    exact le_of_eq (by unfold lowerCoeff; ring)
  · exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem lower_at_scale {g : ℕ} (h : HighGirth D g) (hγ : 0 < γ) (f : Profile (Fin r))
    (b : Bool) (T : (single D h.large hγ).Presentation f b) :
    lowerCoeff * γ * scale r ≤ worst f := by
  obtain ⟨h1,h2⟩ := h.lower hγ f b T
  obtain ⟨hl,hu⟩ := unit_compare h.pos
  exact (compare_units hγ hl hu).1.trans (h1.trans h2)

end
end PaperMath.Graph
