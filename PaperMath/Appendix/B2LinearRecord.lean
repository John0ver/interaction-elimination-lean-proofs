module

public import PaperMath.Appendix.B2General
public import PaperMath.Appendix.A1Matrix

/-! The paper's binary worlds and ordered blocks in the unrestricted
scripted-prefix comparison. Block values are represented by zero extension
off their current block. No other coordinates are exposed. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open MeasureTheory Filter
open scoped Classical
variable {ι ρ A E : Type*} {m : ℕ}

abbrev BlockAnswer (ι : Type*) := (ι → ZMod 2) × Bool

def observedBits (x : ι → ZMod 2) : ι → Bool := fun i => decide (x i ≠ 0)

theorem observedBits_eq_iff (x y : ι → ZMod 2) (i : ι) :
    observedBits x i = observedBits y i ↔ x i = y i := by
  have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by
    intro b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h (x i) with hx|hx <;> rcases h (y i) with hy|hy <;> simp [observedBits,hx,hy]

def blockAnswer (stage : ι → Fin m) (u : Bool) (x : ι → ZMod 2) (j : ℕ) : BlockAnswer ι :=
  (fun i => if (stage i).val = j then x i else 0, u)

theorem blockAnswer_eq_iff (stage : ι → Fin m) (u : Bool) (x y : ι → ZMod 2) (j : ℕ) :
    blockAnswer stage u x j = blockAnswer stage u y j ↔
      ∀ i, (stage i).val = j → x i = y i := by
  constructor
  · intro h i hi
    simpa [blockAnswer,hi] using congrFun (congrArg Prod.fst h) i
  · intro h
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : (stage i).val = j
    · simp [blockAnswer,hi,h i hi]
    · simp [blockAnswer,hi]

theorem earlier_answers (stage : ι → Fin m) (u : Bool) (x y : ι → ZMod 2)
    (j : ℕ) (h : ∀ i, (stage i).val < j → x i = y i) :
    ∀ k, k < j → blockAnswer stage u x k = blockAnswer stage u y k := by
  intro k hk
  exact (blockAnswer_eq_iff stage u x y k).2 (fun i hi => h i (hi.symm ▸ hk))

variable [Fintype ι] [MeasurableSpace A] [MeasurableSpace E]
variable (μA : Measure A) (μE : Measure E) [IsProbabilityMeasure μA] [IsProbabilityMeasure μE]
variable {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
namespace Rules

/-- B.10–B.11 directly on x, y, the record Mx, and the actual changed
coordinates of the block. The extension of the preceding truth is arbitrary,
the current answer can differ, and future blocks are unrestricted. -/
theorem appendix_B2_matrix (P : Rules ι (BlockAnswer ι) (ρ → ZMod 2) A E)
    (hm : P.MeasurablePolicy) (M : Matrix ρ ι (ZMod 2))
    (stage : ι → Fin m) (hloc : P.LocalQueries (fun i => (stage i).val))
    (u : Bool) (j : Fin m) (s : List SignatureEvent) (x : ι → ZMod 2)
    (hp8 : ∀ i, 1/8 ≤ p i) (hp38 : ∀ i, p i ≤ 3/8) {δ : ℝ}
    (hrisk : ∀ y, (law μA μE hp hp').real (P.eventualEvent (M.mulVec y) (blockAnswer stage u y)
      (m-1) (observedBits y) (some (.chosen (blockAnswer stage u y (m-1)))))ᶜ ≤ δ) :
    (∀ t, 0 ≤ P.alpha μE (blockAnswer stage u x) j.val s t ∧
      P.alpha μE (blockAnswer stage u x) j.val s t ≤ 1) ∧
    (∀ y, (∀ i, (stage i).val < j.val → x i = y i) →
      P.alpha μE (blockAnswer stage u x) j.val s = P.alpha μE (blockAnswer stage u y) j.val s) ∧
    (law μA μE hp hp').real (P.successWithSignature (M.mulVec x) (blockAnswer stage u x)
      (m-1) (observedBits x) s) ≤ P.alpha μE (blockAnswer stage u x) j.val s (M.mulVec x) ∧
    ∀ y, (∀ i, (stage i).val < j.val → x i = y i) →
      (∃ i, (stage i).val = j.val ∧ x i ≠ y i) →
      P.alpha μE (blockAnswer stage u x) j.val s (M.mulVec y) *
        (∫ z in P.successWithSignature (M.mulVec x) (blockAnswer stage u x) (m-1) (observedBits x) s,
          (1/7 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i => (stage i).val = j.val ∧ x i ≠ y i),
            P.successCalls (M.mulVec x) (blockAnswer stage u x) (m-1) (observedBits x) z i)
              ∂law μA μE hp hp') ≤ δ := by
  have hj : j.val ≤ m-1 := by omega
  refine ⟨P.alpha_bounds μE _ _ _,fun y hy => P.alpha_previous μE _ _ _
    (earlier_answers stage u x y j.val hy) _, P.q_le_alpha μA μE hp hp' _ _ _ _ hj _ _,?_⟩
  rintro y hy ⟨i,hi,hneq⟩
  have hprev := earlier_answers stage u x y j.val hy
  have hdiff : blockAnswer stage u x j.val ≠ blockAnswer stage u y j.val :=
    fun he => hneq ((blockAnswer_eq_iff stage u x y j.val).mp he i hi)
  obtain ⟨hc,hD⟩ := P.local_difference _ hloc j.val (observedBits x) (observedBits y)
    (fun k hk => (observedBits_eq_iff x y k).mpr (hy k hk))
  have h := P.signed_comparison μA μE hp hp' hm (M.mulVec x) (M.mulVec y)
    (blockAnswer stage u x) (blockAnswer stage u y) (m-1) j.val hj
    (observedBits x) (observedBits y) _ s hprev hdiff hc hD hp8 hp38
  simpa only [currentDifference,decide_eq_true_eq,ne_eq,observedBits_eq_iff] using h.trans (hrisk y)

end Rules
end
end PaperMath.Transcript.Protocol
