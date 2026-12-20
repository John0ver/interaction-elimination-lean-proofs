module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

@[expose] public section

namespace PaperMath

noncomputable section
open scoped Classical

/-- A finite counting form of the independent-translate covering argument.
The hypothesis is a strict numerical count, not a covering assumption. -/
theorem exists_translate_cover_of_count {H : Type*} [Fintype H] [AddCommGroup H]
    (D : Finset H) (M : ℕ)
    (hcount : Fintype.card H * (Fintype.card H - D.card) ^ M < (Fintype.card H) ^ M) :
    ∃ v : Fin M → H, ∀ x : H, ∃ i : Fin M, x - v i ∈ D := by
  classical
  by_contra h
  push Not at h
  choose x hx using h
  let f : (Fin M → H) → H × (Fin M → {u : H // u ∉ D}) :=
    fun v => ⟨x v, fun i => ⟨x v - v i, hx v i⟩⟩
  have hf : Function.Injective f := by
    intro v w hvw
    have hfirst := congrArg Prod.fst hvw
    change x v = x w at hfirst
    funext i
    have hsecond := congrArg (fun p : H × (Fin M → {u : H // u ∉ D}) => (p.2 i).val) hvw
    change x v - v i = x w - w i at hsecond
    rw [hfirst] at hsecond
    exact sub_right_inj.mp hsecond
  have hcard := Fintype.card_le_of_injective f hf
  have hcompl : Fintype.card {u : H // u ∉ D} = Fintype.card H - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, hcompl] at hcard
  omega

/-- The ceiling used in the translate cover always beats the union bound. -/
theorem translate_cover_count_strict {N d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (hdN : d ≤ N) :
    let M := Nat.ceil ((Real.log N + 1) * N / d)
    N * (N - d) ^ M < N ^ M := by
  let M := Nat.ceil ((Real.log N + 1) * N / d)
  have hNpos : 0 < N := by linarith
  have hdelta : 0 < d / N := div_pos hd hNpos
  have hcancel : (d / N) * N = d := div_mul_cancel₀ d hNpos.ne'
  have hceil := Nat.le_ceil ((Real.log N + 1) * N / d)
  have hM : Real.log N + 1 ≤ (M : ℝ) * (d / N) := by
    have hmul := mul_le_mul_of_nonneg_right hceil hdelta.le
    have heq : ((Real.log N + 1) * N / d) * (d / N) = Real.log N + 1 := by
      field_simp
    rw [heq] at hmul
    exact hmul
  have hbase : N - d ≤ N * Real.exp (-(d / N)) := by
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d / N))) hNpos.le
    nlinarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ N - d) hbase M
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  have hexp : N * Real.exp ((M : ℝ) * (-(d / N))) < 1 := by
    calc
      _ = Real.exp (Real.log N + (M : ℝ) * (-(d / N))) := by
        rw [Real.exp_add, Real.exp_log hNpos]
      _ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  calc
    N * (N - d) ^ M ≤ N * (N ^ M * Real.exp ((M : ℝ) * (-(d / N)))) :=
      mul_le_mul_of_nonneg_left hp hNpos.le
    _ = N ^ M * (N * Real.exp ((M : ℝ) * (-(d / N)))) := by ring
    _ < N ^ M * 1 := mul_lt_mul_of_pos_left hexp (pow_pos hNpos M)
    _ = N ^ M := mul_one _

/-- A fixed public list of this many translates covers every point of the group. -/
theorem exists_translate_cover {H : Type*} [Fintype H] [AddCommGroup H]
    (D : Finset H) (hD : D.Nonempty) :
    let M := Nat.ceil ((Real.log (Fintype.card H : ℝ) + 1) *
      (Fintype.card H : ℝ) / (D.card : ℝ))
    ∃ v : Fin M → H, ∀ x : H, ∃ i : Fin M, x - v i ∈ D := by
  let M := Nat.ceil ((Real.log (Fintype.card H : ℝ) + 1) *
    (Fintype.card H : ℝ) / (D.card : ℝ))
  apply exists_translate_cover_of_count D M
  have hN : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  have hdN : (D.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ D
  have h := translate_cover_count_strict hN hd hdN
  change (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - (D.card : ℝ)) ^ M <
    (Fintype.card H : ℝ) ^ M at h
  have hcast : ((Fintype.card H * (Fintype.card H - D.card) ^ M : ℕ) : ℝ) <
      ((Fintype.card H ^ M : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Finset.card_le_univ D)] using h
  exact_mod_cast hcast

end
end PaperMath
