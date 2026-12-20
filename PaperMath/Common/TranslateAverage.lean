module

public import PaperMath.Common.TranslateCover

/-! F.7. Exact incidence identity and the fraction covered by a largest intersection. -/
@[expose] public section
namespace PaperMath.TranslateAverage
noncomputable section
open scoped Classical
variable {H : Type*} [Fintype H] [AddCommGroup H]

/-- Points of the remaining set hit by a given translate. -/
def hit (D U : Finset H) (v : H) := U.filter fun x => x-v ∈ D

omit [Fintype H] in
theorem subset (D U : Finset H) (v : H) : hit D U v ⊆ U := Finset.filter_subset _ _

theorem incidence (D U : Finset H) :
    (∑ v : H, (hit D U v).card) = U.card * D.card := by
  have h (x : H) : (∑ v : H, if x-v ∈ D then 1 else 0 : ℕ) = D.card := by
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun v _ => x-v)
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro a _ b _ he
      exact sub_right_injective he
    · intro d hd
      exact ⟨x-d,by simp [hd],by simp⟩
  simp only [hit,Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [h,Finset.sum_const,smul_eq_mul]

def maximizes (D U : Finset H) (v : H) := ∀ w : H, (hit D U w).card ≤ (hit D U v).card

theorem exists_max (D U : Finset H) : ∃ v, maximizes D U v := by
  obtain ⟨v,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun w => (hit D U w).card) Finset.univ_nonempty
  exact ⟨v,fun w => h w (Finset.mem_univ w)⟩

theorem average {D U : Finset H} {v : H} (h : maximizes D U v) :
    U.card * D.card ≤ Fintype.card H * (hit D U v).card := by
  rw [← incidence]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun w _ => h w))

theorem residual {D U : Finset H} {v : H} (h : maximizes D U v) :
    (U \ hit D U v).card * Fintype.card H ≤ U.card * (Fintype.card H - D.card) := by
  rw [Finset.card_sdiff_of_subset (subset D U v),Nat.sub_mul,Nat.mul_sub]
  exact Nat.sub_le_sub_left ((average h).trans_eq (Nat.mul_comm ..)) _

end
end PaperMath.TranslateAverage
