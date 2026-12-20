module

public import PaperMath.Appendix.B4
public import PaperMath.Appendix.E1

/-! Definition 2.1 and equations (2.1)–(2.2). A profile records the
fee expectation at every word and both values of the agent bit. Finite
worst-case fees suffice in the presence of a finite admissible witness. -/
@[expose] public section
namespace PaperMath.Fees
noncomputable section
open MeasureTheory Observation LinearStageExecution
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {m : ℕ}

abbrev Profile (ι : Type*) := (ι → ZMod 2) → Bool → ℝ

/-- The finite world supremum. -/
def worst (f : Profile ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun xb : (ι → ZMod 2) × Bool => f xb.1 xb.2)

theorem worst_le (f : Profile ι) {K : ℝ} : worst f ≤ K ↔ ∀ x b, f x b ≤ K := by
  simp [worst,Finset.sup'_le_iff]

theorem le_worst (f : Profile ι) (x : ι → ZMod 2) (b : Bool) : f x b ≤ worst f :=
  (worst_le f).mp le_rfl x b

def optimum (S : Set (Profile ι)) : ℝ := sInf (worst '' S)

theorem lower {S : Set (Profile ι)} {a : ℝ} (hne : S.Nonempty)
    (h : ∀ f ∈ S, a ≤ worst f) : a ≤ optimum S :=
  le_csInf (hne.image worst) (by rintro _ ⟨f,hf,rfl⟩; exact h f hf)

theorem upper {S : Set (Profile ι)} {a : ℝ}
    (h : ∀ f ∈ S, a ≤ worst f) {f} (hf : f ∈ S) : optimum S ≤ worst f := by
  have hb : BddBelow (worst '' S) := ⟨a, by rintro _ ⟨g,hg,rfl⟩; exact h g hg⟩
  exact csInf_le hb (Set.mem_image_of_mem _ hf)

theorem inclusion {S T : Set (Profile ι)} {a : ℝ}
    (h : ∀ f ∈ S, a ≤ worst f) (ht : T.Nonempty) (hi : T ⊆ S) :
    optimum S ≤ optimum T :=
  lower ht (fun _ hf => upper h (hi hf))

structure Classes (ι : Type*) where
  ongoing : Set (Profile ι)
  initial : Set (Profile ι)
  linear : Set (Profile ι)
  initial_ongoing : initial ⊆ ongoing
  linear_initial : linear ⊆ initial

namespace Classes
variable (S : Classes ι)
abbrev ad := optimum S.ongoing
abbrev pre := optimum S.initial
abbrev lin := optimum S.linear

theorem equation_22 {a : ℝ} (h : ∀ f ∈ S.ongoing, a ≤ worst f) (hl : S.linear.Nonempty) :
    S.ad ≤ S.pre ∧ S.pre ≤ S.lin :=
  ⟨inclusion h (hl.mono S.linear_initial) S.initial_ongoing,
    inclusion (fun f hf => h f (S.initial_ongoing hf)) hl S.linear_initial⟩

/-- Transfer protocol-wise bounds to exact infima. The two witnesses are
evaluated using their actual costs. No minimizer is required. -/
theorem compare {a b c d : ℝ} (ha : ∀ f ∈ S.ongoing, a ≤ worst f)
    (hc : ∀ f ∈ S.linear, c ≤ worst f) {P Q : Profile ι}
    (hp : P ∈ S.initial) (hq : Q ∈ S.linear)
    (hb : ∀ x t, P x t ≤ b) (hd : ∀ x t, Q x t ≤ d) :
    (a ≤ S.ad ∧ S.ad ≤ S.pre ∧ S.pre ≤ b) ∧
      (c ≤ S.lin ∧ S.lin ≤ d) ∧ S.pre ≤ S.lin := by
  obtain ⟨h1,h2⟩ := S.equation_22 ha ⟨Q,hq⟩
  exact ⟨⟨lower ⟨P,S.initial_ongoing hp⟩ ha,h1,
    (upper (fun f hf => ha f (S.initial_ongoing hf)) hp).trans ((worst_le P).mpr hb)⟩,
    ⟨lower ⟨Q,hq⟩ hc,(upper hc hq).trans ((worst_le Q).mpr hd)⟩,h2⟩

end Classes

variable {M : Matrix ρ ι (ZMod 2)} {stage : ι → Fin m} {δ w γ : ℝ}

def initialProfile (P : D2.InitialProcedure M stage δ w γ) : Profile ι := fun x _ =>
  ∑ s, P.law x s * (γ * ((∑ j, P.bits j : ℕ) : ℝ) +
    w * (P.calls (P.encode (M.mulVec x)) s : ℝ))

def linearProfile (P : E1Upper.FixedLinearProcedure M stage δ w γ) : Profile ι := fun x _ =>
  ∑ s, P.law x s * (γ * ((∑ j, P.bits j : ℕ) : ℝ) +
    w * (P.calls (P.encode (M.mulVec x)) s : ℝ))

theorem initial_worst (P : D2.InitialProcedure M stage δ w γ) :
    worst (initialProfile P) ≤ D2.feeConstant * γ * workflowPhi M stage :=
  (worst_le _).mpr fun x _ => P.expected_fee x

theorem linear_worst (Q : E1Upper.FixedLinearProcedure M stage δ w γ) :
    worst (linearProfile Q) ≤ D2.feeConstant * γ * workflowG M stage :=
  (worst_le _).mpr fun x _ => Q.expected_fee x

local instance (stage : ι → Fin m) (j : Fin m) : DecidableEq (BoundedBlock.Block stage j) :=
  Classical.decEq _

/-- Zero-bit construction used in the bounded-width branch. -/
def majorityProfile (stage : ι → Fin m) (p : ι → ℝ) (δ w : ℝ) : Profile ι := fun x _ =>
  let n := BoundedBlock.samples (Fintype.card ι) δ
  ∑ u, BoundedBlock.law stage p x n u * (w * (BoundedBlock.calls stage n u : ℝ))

set_option maxHeartbeats 800000 in
theorem majority_worst (stage : ι → Fin m) (p : ι → ℝ)
    (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (hR : 16 ≤ Fintype.card ι)
    (hd : 0 < δ) (hL : 8 * Real.log ((Fintype.card ι:ℝ)+1) ≤ Real.log (1/δ))
    (hw : 0 < w) (hprice : w * Real.log (1/δ) ≤ 2*γ) :
    worst (majorityProfile stage p δ w) ≤ 112 * γ * Fintype.card ι := by
  have h := BoundedBlock.appendix_B6_upper stage p
    (fun i => by linarith [(hp i).1]) (fun i => (hp i).2) hR hd hL hw.le hprice
  dsimp only at h
  apply (worst_le (majorityProfile stage p δ w)).mpr
  intro x _
  unfold majorityProfile
  exact (h.2.2 x).2.2.2.2

end
end PaperMath.Fees
