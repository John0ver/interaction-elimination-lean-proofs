module

public import PaperMath.Common.GraphIndependence
public import PaperMath.Common.GraphTail
public import PaperMath.Common.GraphTraceCount
public import PaperMath.Common.GraphHeavy

/-! L.29–L.30. Union bound over heavy subsets of a circuit and then over all labelled circuits by length. The estimates hold for every allowed noise vector. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


variable {g : ℕ} {δ : ℝ} {p : Fin r → ℝ}

theorem Noise.subset_rate (h : Noise p) (δ : ℝ) (S : Edges r) :
    prob (flips p (samples δ)) (fun w => S ⊆ supp (errorWord w)) ≤ (qbar δ)^S.card := by
  rw [error_independent,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => h.rate_nonneg _ i) (fun i _ => h.error_le δ i)

theorem Noise.heavy (h : Noise p) (δ : ℝ) (C : Edges r) :
    prob (flips p (samples δ)) (fun w => Heavy (supp (errorWord w)) C) ≤
      (2*Real.sqrt (qbar δ))^C.card := by
  let event := fun S : Edges r => fun w : Tape r (samples δ) =>
    C.card ≤ 2*S.card ∧ S ⊆ supp (errorWord w)
  have hh (S : Edges r) :
      prob (flips p (samples δ)) (event S) ≤ (Real.sqrt (qbar δ))^C.card := by
    by_cases hs : C.card ≤ 2*S.card
    · apply (prob_mono (F := fun w => S ⊆ supp (errorWord w)) (h.flips_nonneg _) (fun w (hw : event S w) => hw.2)).trans
      apply (h.subset_rate δ S).trans
      have hq : Real.sqrt (qbar δ) ≤ 1 := Real.sqrt_le_iff.mpr
        ⟨zero_le_one,(qbar_small δ).trans (by norm_num)⟩
      have hpow := pow_le_pow_of_le_one (Real.sqrt_nonneg _) hq hs
      rwa [pow_mul,Real.sq_sqrt (qbar_pos δ).le] at hpow
    · simp [prob,event,hs,flag]
  apply (prob_cover (h.flips_nonneg _) C.powerset event ?_).trans
  · apply (Finset.sum_le_sum (fun S _ => hh S)).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,mul_pow]
    norm_cast
  · intro w hw
    exact ⟨C ∩ supp (errorWord w),Finset.mem_powerset.mpr Finset.inter_subset_left,
      hw,Finset.inter_subset_right⟩

def badCycle (D : Mat n r) (s k : ℕ) (w : Tape r s) : Prop :=
  ∃ C ∈ cycles D k, Heavy (supp (errorWord w)) C

theorem badCycle_bound (hD : Incidence D) (hb : Bounded D) (hp : Noise p) (δ : ℝ) (k : ℕ) :
    prob (flips p (samples δ)) (badCycle D (samples δ) k) ≤ (n:ℝ)*ratio δ^k := by
  apply (prob_cover (hp.flips_nonneg _) (cycles D k)
    (fun C w => Heavy (supp (errorWord w)) C) (fun _ h => h)).trans
  calc
    _ ≤ ∑ _C ∈ cycles D k, (2*Real.sqrt (qbar δ))^k := by
      apply Finset.sum_le_sum
      intro C hC
      simpa only [(mem_cycles.mp hC).2] using hp.heavy δ C
    _ ≤ ((n:ℝ)*8^k)*(2*Real.sqrt (qbar δ))^k := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cycle_card hD hb k) (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow,← mul_assoc (8:ℝ)]; norm_num [ratio]

theorem kernel_series (h : HighGirth D g) (hp : Noise p) (δ : ℝ) :
    prob (flips p (samples δ)) (fun w => Ambiguous D (errorWord w)) ≤
      (n:ℝ)*∑ i ∈ Finset.range (r+1), ratio δ ^ (g+i) := by
  apply (prob_cover (hp.flips_nonneg _) (Finset.range (r+1))
    (fun i => badCycle D (samples δ) (g+i)) ?_).trans
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => badCycle_bound h.2.1.1.1 h.2.1.2.1 hp δ (g+i))
  · intro w hw
    obtain ⟨C,hc,hm⟩ := hw.offending
    have hg := h.2.1.2.2.2.2.1 C hc
    have hr := (Finset.card_le_univ C).trans_eq (Fintype.card_fin r)
    exact ⟨C.card-g,Finset.mem_range.mpr (by omega),C,mem_cycles.mpr ⟨hc,by omega⟩,hm⟩

theorem kernel_ambiguity (h : HighGirth D g) (hp : Noise p) (hd : 0 < δ) (he : δ ≤ 1/8) :
    prob (flips p (samples δ)) (fun w => Ambiguous D (errorWord w)) ≤
      2*(n:ℝ)^((-11:ℝ)/4) ∧ 2*(n:ℝ)^((-11:ℝ)/4) < 1/32 := by
  have hr := (ratio_small hd he).1.trans (ratio_small hd he).2.le
  have hs := geometric_tail (ratio_nonneg δ) (hr.trans (by norm_num)) g (r+1)
  refine ⟨(kernel_series h hp δ).trans ?_,h.1.tail_lt⟩
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
    h.power_tail (ratio_nonneg δ) hr]

end
end PaperMath.Graph
