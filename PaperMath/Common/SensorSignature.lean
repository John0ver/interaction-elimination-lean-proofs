module

public import PaperMath.Common.SensorLedger

/-! B.19 for local queries. Empty public words are retained on the actual tapes, including private abandonment. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

section
open MeasureTheory Filter Transcript.Protocol SignatureCounting
namespace Experiment
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ I A E m)

abbrev signed (x : ι → ZMod 2) (j : ℕ) (s : Word) : Set (Sample A E I) :=
  X.P.successWithSignature (X.M.mulVec x) (X.answer x) j (X.data x) s

def q (x : ι → ZMod 2) (s : Word) : ℝ := X.μ.real (X.signed x (m-1) s)

theorem q_nonneg (x : ι → ZMod 2) (s : Word) : 0 ≤ X.q x s := measureReal_nonneg

theorem measurable_signed (x : ι → ZMod 2) (j : ℕ) (s : Word) :
    MeasurableSet (X.signed x j s) :=
  X.P.measurableSet_successWithSignature X.measurable _ _ _ _ _

theorem signed_subset (x : ι → ZMod 2) (j : ℕ) (s : Word) :
    X.signed x j s ⊆ X.G x j :=
  X.P.successWithSignature_subset_completed _ _ _ _ _

theorem signed_disjoint (x : ι → ZMod 2) (j : ℕ) :
    Pairwise (fun s t => Disjoint (X.signed x j s) (X.signed x j t)) := by
  intro s t hne
  apply Set.disjoint_left.mpr
  intro z hs ht
  obtain ⟨H,obs,eh,es⟩ := (X.P.successWithSignature_iff _ _ _ _ _ _).mp hs
  obtain ⟨H',obs',eh',et⟩ := (X.P.successWithSignature_iff _ _ _ _ _ _).mp ht
  cases Option.some.inj (eh.symm.trans eh')
  exact hne (es.symm.trans et)

namespace Ledger
variable {X} (C : X.Ledger)

theorem successful_word (x : ι → ZMod 2) (hm : 0 < m) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → ∃ s ∈ words (C.paid x z) m, z ∈ X.signed x (m-1) s := by
  filter_upwards [C.records x] with z hz
  intro he
  obtain ⟨n,H,obs,ht,_⟩ := X.P.successTrace_witness _ _ _ _ z he
  have hH := X.P.chosen_completed _ _ _ _ _ _ _ _ H obs ht
  have hpaid := ((hz (m-1) le_rfl n H obs ht).2 rfl).2
  let L := H ++ [.submitted (X.answer x (m-1))]
  have hc : completed L = m := by
    rw [completed_submitted,hH]
    omega
  have hp : paidLength L = C.paid x z := by simpa [L,paidLength] using hpaid
  refine ⟨signature L,?_,n,H,obs,ht,rfl⟩
  simpa only [hp,hc] using signature_mem L

theorem successful_short (x : ι → ZMod 2) (hm : 0 < m) (ℓ : ℕ) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → C.paid x z ≤ ℓ →
      ∃ s ∈ shortWords ℓ m, z ∈ X.signed x (m-1) s := by
  filter_upwards [C.successful_word x hm] with z hz
  intro he hl
  obtain ⟨s,hs,hz'⟩ := hz he
  exact ⟨s,Finset.mem_biUnion.mpr ⟨C.paid x z,Finset.mem_range.mpr (by omega),hs⟩,hz'⟩

/-- A whole-chain success with no paid bit reaches the first correct
submission on the empty public script. This implication is only used to
lower-bound the probability of the larger first-stage event E₀. -/
theorem first_free (x : ι → ZMod 2) (hm : 0 < m) :
    ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → C.paid x z = 0 → z ∈ X.signed x 0 [.completion] := by
  filter_upwards [C.successful_word x hm] with z hz
  intro he hzero
  obtain ⟨s,hs,n,H,obs,ht,es⟩ := hz he
  rw [hzero,words,Finset.mem_singleton] at hs
  obtain ⟨L,reads,hd,_,_,hn,_⟩ := X.P.project_signed_trace _ _ _ _ (m-1) 0 (Nat.zero_le _)
    (fun _ => false) (fun _ _ _ _ => rfl) n _ _ H obs ht
  have hhead : List.replicate m SignatureEvent.completion =
      .completion :: List.replicate (m-1) .completion := by
    cases m with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  rw [es,hs,hhead] at hd
  simp [Rules.decodePrefix,completed] at hd
  subst L
  exact ⟨n,[],reads,hn,rfl⟩

end Ledger
end Experiment
end

section
namespace Experiment
open MeasureTheory Filter Transcript.Protocol
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  {X : Experiment ι ρ I A E m} {w γ K δ : ℝ}

namespace Ledger
variable (C : X.Ledger)

theorem meanPaid_nonneg (x : ι → ZMod 2) : 0 ≤ C.meanPaid x :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem meanQueries_nonneg (x : ι → ZMod 2) (i : ι) : 0 ≤ C.meanQueries x i :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem meanPaid_le (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) : C.meanPaid x ≤ K / γ := by
  rw [le_div_iff₀ hg, mul_comm]
  exact (le_add_of_nonneg_right (mul_nonneg hw.le
    (Finset.sum_nonneg fun i _ => C.meanQueries_nonneg x i))).trans (C.budget_split hw hg hK x)

theorem meanQueries_le (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (x : ι → ZMod 2) : (∑ i, C.meanQueries x i) ≤ K / w := by
  rw [le_div_iff₀ hw, mul_comm]
  exact (le_add_of_nonneg_left (mul_nonneg hg.le (C.meanPaid_nonneg x))).trans
    (C.budget_split hw hg hK x)

theorem paid_cutoff (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hrisk : X.Reliable δ) (x : ι → ZMod 2) (ℓ : ℕ)
    (U : Set (Sample A E I)) (hU : MeasurableSet U)
    (hkeep : ∀ᵐ z ∂X.μ, z ∈ X.G x (m-1) → C.paid x z ≤ ℓ → z ∈ U) :
    1 - δ - (K/γ) / ((ℓ:ℝ)+1) ≤ X.μ.real U := by
  let G := X.G x (m-1)
  let f := fun _ : Sample A E I => (1:ℝ)
  let c := fun z => (C.paid x z : ℝ) / ((ℓ:ℝ)+1)
  have hi : Integrable f X.μ := integrable_const _
  have hc : Integrable c X.μ := (C.paid_integrable hw.le hg hK x).div_const _
  have hpt : G.indicator f ≤ᵐ[X.μ] U.indicator f + c := by
    filter_upwards [hkeep] with z hz
    have hcn : 0 ≤ c z := by unfold c; positivity
    rw [Pi.add_apply]
    by_cases h : z ∈ G
    · rw [Set.indicator_of_mem h]
      by_cases hu : z ∈ U
      · rw [Set.indicator_of_mem hu]
        exact le_add_of_nonneg_right hcn
      · have hn : ℓ + 1 ≤ C.paid x z := Nat.lt_of_not_ge (fun hl => hu (hz h hl))
        rw [Set.indicator_of_notMem hu,zero_add]
        change (1:ℝ) ≤ (C.paid x z : ℝ) / ((ℓ:ℝ)+1)
        rw [le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast hn
    · rw [Set.indicator_of_notMem h]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) hcn
  have hint := integral_mono_ae (hi.indicator (X.measurable_G x (m-1))) ((hi.indicator hU).add hc) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hi.indicator hU) hc, integral_indicator (X.measurable_G x (m-1)),
    integral_indicator hU] at hint
  simp only [f,c,setIntegral_const,smul_eq_mul,mul_one,integral_div] at hint
  have hm := div_le_div_of_nonneg_right (C.meanPaid_le hw hg hK x)
    (by positivity : 0 ≤ (ℓ:ℝ)+1)
  unfold meanPaid at hm
  linarith only [hint,hm,X.success_mass hrisk x (m-1) le_rfl]

theorem first_mass (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hrisk : X.Reliable δ) (x : ι → ZMod 2) (hm : 0 < m) :
    1 - δ - K/γ ≤ X.μ.real (X.signed x 0 [.completion]) := by
  simpa using C.paid_cutoff hw hg hK hrisk x 0 (X.signed x 0 [.completion])
    (X.measurable_signed _ _ _) (by simpa using C.first_free x hm)

end Ledger
end Experiment
end

section
open MeasureTheory Filter Transcript.Protocol
namespace Experiment
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ} [MeasurableSpace A] [MeasurableSpace E]
  (X : Experiment ι ρ I A E m) {w γ K δ : ℝ}

theorem first_comparison (hrisk : X.Reliable δ) (i : ι) (hi : (X.stage i).val = 0) :
    (∫ z in X.signed 0 0 [.completion], (1/7 : ℝ) ^ X.calls 0 0 z i ∂X.μ) ≤ δ := by
  let y := fun k : ι => if k = i then (1 : ZMod 2) else 0
  have hn : (0 : ι → ZMod 2) i ≠ y i := by simp [y]
  have ha : X.answer 0 0 ≠ X.answer y 0 :=
    fun h => hn ((blockAnswer_eq_iff X.stage X.u 0 y 0).mp h i hi)
  let D := currentDifference (fun k => (X.slot k).val) 0 (X.data 0) (X.data y)
  obtain ⟨hc,hD⟩ := X.P.local_difference _ X.localQueries 0 (X.data 0) (X.data y)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have h := X.P.signed_comparison X.privateA X.privateE X.nonnegative X.le_one X.measurable
    (X.M.mulVec 0) (X.M.mulVec y) (X.answer 0) (X.answer y) 0 0 le_rfl
    (X.data 0) (X.data y) D [.completion]
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) ha hc hD X.low X.high
  have hf : Finset.univ.filter (fun k => (X.stage k).val = 0 ∧
      (0 : ι → ZMod 2) k ≠ y k) = {i} := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [hi,y]
    · simp [y,hk]
  have hα : X.P.alpha X.privateE (X.answer 0) 0 [.completion] (X.M.mulVec y) = 1 := by
    simp [Rules.alpha, Rules.decodePrefix,completed,Rules.Compatible]
  rw [hα,one_mul] at h
  have hdis := X.discount 0 y 0 0 (X.signed 0 0 [.completion])
  rw [hf] at hdis
  simp only [Finset.sum_singleton] at hdis
  refine (hdis.trans h).trans ((measureReal_mono ?_).trans (hrisk y))
  exact Set.compl_subset_compl.mpr (X.P.success_subset_earlier _ _ _ _ (Nat.zero_le _) _)

namespace Ledger
variable {X} (C : X.Ledger)

theorem first_count (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (i : ι) (hi : (X.stage i).val = 0)
    (hq : 1/2 ≤ X.μ.real (X.signed 0 0 [.completion])) :
    Real.log (1/δ) / 4 ≤ Real.log 7 * C.meanQueries 0 i := by
  have hf := C.prefix_integrable hw hg.le hK 0 0 (Nat.zero_le _) i
  have hq0 : 0 < X.μ.real (X.signed 0 0 [.completion]) := by linarith
  have hm := X.measurable_calls 0 0 i
  have h := log_count_lower hm _ hf.integrableOn hq0 hd (X.first_comparison hrisk i hi)
  refine (half_log_count hd hL hq).trans (h.trans (mul_le_mul_of_nonneg_left ?_
    (Real.log_pos (by norm_num : (1:ℝ)<7)).le))
  apply (setIntegral_le_integral hf (Eventually.of_forall fun _ => Nat.cast_nonneg _)).trans
  exact integral_mono_ae hf (C.queries_integrable hw hg.le hK 0 i) (C.prefix_le 0 0 (Nat.zero_le _) i)

theorem first_fee (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (i : ι) (hi : (X.stage i).val = 0) (hsmall : K / γ < 1/4) :
    w * Real.log (1/δ) / (4 * Real.log 7) ≤ K := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hq : 1/2 ≤ X.μ.real (X.signed 0 0 [.completion]) := by
    have hm := C.first_mass hw hg hK hrisk 0 (Nat.zero_lt_of_lt (X.stage i).isLt)
    linarith [small_risk hd hL]
  have h := C.first_count hw hg hK hd hL hrisk i hi hq
  have hc := (Finset.single_le_sum (f := C.meanQueries 0)
    (fun k _ => C.meanQueries_nonneg 0 k) (Finset.mem_univ i)).trans
      (C.meanQueries_le hw hg hK 0)
  rw [le_div_iff₀ hw] at hc
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc h7.le,mul_le_mul_of_nonneg_left h hw.le]

theorem appendix_B19 (hw : 0 < w) (hg : 0 < γ) (hK : C.Budget w γ K)
    (hd : 0 < δ) (hL : Real.log 17 ≤ Real.log (1/δ)) (hrisk : X.Reliable δ)
    (hprice : γ/2 ≤ w * Real.log (1/δ)) (i : ι) (hi : (X.stage i).val = 0) :
    min (1/4) (1/(8 * Real.log 7)) ≤ K/γ ∧
    (1:ℝ)/16 < min (1/4) (1/(8 * Real.log 7)) := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  constructor
  · by_cases hs : K/γ < 1/4
    · apply (min_le_right _ _).trans
      have h := C.first_fee hw hg hK hd hL hrisk i hi hs
      rw [div_le_iff₀ (by positivity)] at h
      rw [div_le_div_iff₀ (by positivity) hg]
      linarith
    · exact (min_le_left _ _).trans (le_of_not_gt hs)
  · apply lt_min (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    linarith [BSC.log_seven_lt_two]

end Ledger
end Experiment
end

end
end PaperMath.Sensors
