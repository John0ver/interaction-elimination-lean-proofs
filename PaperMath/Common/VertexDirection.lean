module

public import PaperMath.Common.GeometricBasicBounds

/-! F.7. A finite rational system has a rational optimal vertex
whenever its set of minimizers is nonempty and compact. Choose a
maximizer of the sum of squares on the optimal face. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def dot (u : ι → ℚ) (x : ι → ℝ) : ℝ := ∑ i, (u i:ℝ) * x i

def feasible (A : κ → ι → ℚ) (b : κ → ℚ) (x : ι → ℝ) : Prop :=
  ∀ k, (b k:ℝ) ≤ dot (A k) x

def active (A : κ → ι → ℚ) (b : κ → ℚ) (x : ι → ℝ) : Set (ι → ℚ) :=
  {u | ∃ k, A k = u ∧ (b k:ℝ) = dot (A k) x}

def shift (x : ι → ℝ) (v : ι → ℚ) (t : ℝ) : ι → ℝ := fun i => x i + t * v i

def squares (x : ι → ℝ) := ∑ i, x i ^ 2

theorem dot_shift (u v : ι → ℚ) (x : ι → ℝ) (t : ℝ) :
    dot u (shift x v t) = dot u x + t * (dotProduct u v : ℚ) := by
  unfold dot shift dotProduct
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem masses (v : ι → ℚ) (x : ι → ℝ) (t : ℝ) :
    certificateMass (shift x v t) + certificateMass (shift x v (-t)) =
      2 * certificateMass x := by
  unfold certificateMass shift
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem squares_strict {v : ι → ℚ} (hv : v ≠ 0) (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    2 * squares x < squares (shift x v t) + squares (shift x v (-t)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hv' : (v i:ℝ) ≠ 0 := by exact_mod_cast (show v i ≠ 0 from hi)
  have hn : 0 < ∑ j, 2 * (t * (v j:ℝ))^2 :=
    Finset.sum_pos' (fun j _ => by positivity)
      ⟨i,Finset.mem_univ _,mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero ht.ne' hv'))⟩
  have he : squares (shift x v t) + squares (shift x v (-t)) - 2 * squares x =
      ∑ j, 2 * (t * (v j:ℝ))^2 := by
    unfold squares shift
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

variable {A : κ → ι → ℚ} {b : κ → ℚ} {x : ι → ℝ}

theorem perturb (hx : feasible A b x) {v : ι → ℚ}
    (hv : v ∈ orthogonal (Submodule.span ℚ (active A b x))) :
    ∀ᶠ t in 𝓝 (0:ℝ), feasible A b (shift x v t) := by
  apply eventually_all.mpr
  intro k
  simp only [dot_shift]
  rcases (hx k).eq_or_lt with he | hl
  · have hh : dotProduct (A k) v = 0 := hv _ (Submodule.subset_span ⟨k,rfl,he⟩)
    exact Eventually.of_forall fun t => by simp [hh,he]
  · have hc : Continuous (fun t : ℝ => dot (A k) x + t * (dotProduct (A k) v : ℚ)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hlim : Tendsto (fun t : ℝ => dot (A k) x + t * (dotProduct (A k) v : ℚ))
        (𝓝 0) (𝓝 (dot (A k) x)) := by simpa using hc.tendsto (0:ℝ)
    exact (hlim.eventually (eventually_gt_nhds hl)).mono fun _ h => h.le

theorem no_direction (hx : feasible A b x)
    (hm : ∀ y, feasible A b y → certificateMass x ≤ certificateMass y)
    (hs : ∀ y, feasible A b y → certificateMass y = certificateMass x →
      squares y ≤ squares x) :
    orthogonal (Submodule.span ℚ (active A b x)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  by_contra hn
  have h1 := perturb hx hv
  have hnlim : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have h2 := (h1.and (hnlim.eventually h1)).filter_mono
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
  obtain ⟨t,⟨hp,hn'⟩,ht⟩ := (h2.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  have h := masses v x t
  have ha := hm _ hp
  have hb := hm _ hn'
  have sp := hs _ hp (by linarith only [h,ha,hb])
  have sn := hs _ hn' (by linarith only [h,ha,hb])
  linarith only [sp,sn,squares_strict hn x ht]

theorem full (hx : feasible A b x)
    (hm : ∀ y, feasible A b y → certificateMass x ≤ certificateMass y)
    (hs : ∀ y, feasible A b y → certificateMass y = certificateMass x →
      squares y ≤ squares x) :
    Submodule.span ℚ (active A b x) = ⊤ := by
  rw [← orthogonal_orthogonal (Submodule.span ℚ (active A b x)),no_direction hx hm hs]
  apply eq_top_iff.mpr
  intro v _ u hu
  change dotProduct u v = 0
  rw [show u = 0 from hu,zero_dotProduct]

end
end PaperMath.RationalVertex
