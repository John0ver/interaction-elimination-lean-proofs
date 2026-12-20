module

public import PaperMath.Common.PrivateSingleton

/-! H.2. Equality between observation-price times the query infimum and all three cost infima. -/
@[expose] public section
namespace PaperMath.Bridge
noncomputable section
open scoped Classical
open Fees Transcript Transcript.Protocol Observation MeasureTheory


namespace Private

variable {ι ρ : Type*} [Fintype ι] {m : ℕ} {W : Workflow ι ρ m}
  {f : Profile ι}

/-- The profile of actual mean query counts, without price weighting. -/
def queryMeans (P : Model W f) : Profile ι :=
  fun x b => ∑ i, (P.C b).meanQueries x i

def soloMeans (W : Workflow ι ρ m) : Set (Profile ι) :=
  {q | ∃ f, ∃ P : Model W f, P.initialAt (fun _ => True) ∧
    (∀ b x, ∀ᵐ z ∂(P.X b).μ, (P.C b).paid x z = 0) ∧ q = queryMeans P}

theorem solo_value (P : Model W f)
    (hp : ∀ b x, ∀ᵐ z ∂(P.X b).μ, (P.C b).paid x z = 0) :
    worst f = W.w * worst (queryMeans P) := by
  have he (x) (b) : f x b = W.w * queryMeans P x b := by
    have hz : (P.C b).meanPaid x = 0 := by
      refine Eq.trans (b := ∫ _z, (0:ℝ) ∂(P.X b).μ) ?_ (by simp)
      apply integral_congr_ae
      filter_upwards [hp b x] with z h
      simp [h]
    rw [(P.view b).fee_eq]
    change W.γ * (P.C b).meanPaid x + W.w * queryMeans P x b = _
    rw [hz,mul_zero,zero_add]
  apply le_antisymm
  · apply (worst_le _).mpr
    intro x b
    rw [he x b]
    exact mul_le_mul_of_nonneg_left (le_worst _ _ _) W.wpos.le
  · rw [← le_div_iff₀' W.wpos]
    apply (worst_le _).mpr
    intro x b
    rw [le_div_iff₀' W.wpos,← he]
    exact le_worst _ _ _

theorem solo_nn (q) (hq : q ∈ soloMeans W) : 0 ≤ worst q := by
  obtain ⟨f,P,_,_,rfl⟩ := hq
  exact le_trans (Finset.sum_nonneg fun i _ => (P.C false).meanQueries_nonneg 0 i)
    (le_worst (queryMeans P) 0 false)

theorem private_query (P : Model W f) (hm : W.M = 0) :
    queryMeans (model P hm) ∈ soloMeans W ∧
      W.w * worst (queryMeans (model P hm)) ≤ worst f := by
  have hp : ∀ b x, ∀ᵐ z ∂((model P hm).X b).μ, ((model P hm).C b).paid x z = 0 :=
    fun _ _ => Filter.Eventually.of_forall fun _ => rfl
  exact ⟨⟨_,model P hm,(linear P hm).phase false,hp,rfl⟩,
    (solo_value (model P hm) hp).symm.le.trans (simulate P hm).2⟩

/-- The infimum M from the opening of H.2, without assuming an optimizer. -/
theorem infimum_eq (hm : W.M = 0) (he : W.δ ≤ 1/8) :
    let M := optimum (soloMeans W)
    W.w * M = (classes W).ad ∧ (classes W).ad = (classes W).pre ∧
      (classes W).pre = (classes W).lin := by
  intro M
  have hn := (available W he).2.2
  obtain ⟨_,⟨P⟩⟩ := (available W he).2.2
  have hs : (soloMeans W).Nonempty := ⟨_,(private_query P hm).1⟩
  refine ⟨le_antisymm ?_ ?_,equality hm he⟩
  · apply Fees.lower hn
    rintro g ⟨D⟩
    obtain ⟨h1,h2⟩ := private_query D hm
    exact (mul_le_mul_of_nonneg_left (Fees.upper solo_nn h1) W.wpos.le).trans h2
  · rw [← div_le_iff₀' W.wpos]
    apply Fees.lower hs
    rintro q ⟨g,D,_,hz,rfl⟩
    rw [div_le_iff₀' W.wpos,← solo_value D hz]
    exact Fees.upper (contains hm).nonnegative (show g ∈ (classes W).ongoing from ⟨D⟩)

end Private

end
end PaperMath.Bridge
