module

public import PaperMath.Appendix.K1

/-! Lemma K.1, (K.5)–(K.6). A row which at least halves the remaining words is independent of every preceding row. -/
@[expose] public section
namespace PaperMath.ResidualChecks
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- Average cardinality of the part left by a single row. -/
def kept (S : Finset (ι → ZMod 2)) (w : ι → ZMod 2) :=
  S.filter fun y => dotProduct w y = 0

theorem mean_kept (W : Submodule (ZMod 2) (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) (hS : ∀ y ∈ S, y ∉ orthogonal W) :
    (∑ w : W, uniformRowWeight W w * ((kept S w.val).card : ℝ)) = S.card / 2 := by
  calc
    _ = ∑ w : W, ∑ y ∈ S, uniformRowWeight W w *
          (if dotProduct w.val y = 0 then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.mul_sum, Finset.sum_boole]
        rfl
    _ = ∑ _y ∈ S, (1 / 2 : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y hy => uniform_row_survival_half W y (hS y hy)
    _ = _ := by simp [div_eq_mul_inv]

theorem exists_half_row (W : Submodule (ZMod 2) (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) (hS : ∀ y ∈ S, y ∉ orthogonal W) :
    ∃ w ∈ W, (kept S w).card ≤ S.card / 2 := by
  have hav : (∑ w : W, uniformRowWeight W w * ((kept S w.val).card : ℝ)) ≤
      ∑ w : W, uniformRowWeight W w * (S.card / 2 : ℝ) := by
    rw [mean_kept W S hS, ← Finset.sum_mul, uniformRowWeight_sum, one_mul]
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  have hp : 0 < uniformRowWeight W w := by unfold uniformRowWeight; positivity
  have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (le_of_mul_le_mul_left hw hp)
  refine ⟨w.val,w.property,Nat.le_div_iff_mul_le (by decide) |>.mpr ?_⟩
  exact_mod_cast h

def survivors (S : Finset (ι → ZMod 2)) {n : ℕ} (v : Fin n → ι → ZMod 2) :=
  S.filter fun y => ∀ i, dotProduct (v i) y = 0

theorem survivors_cons (S : Finset (ι → ZMod 2)) {n : ℕ}
    (v : Fin n → ι → ZMod 2) (w : ι → ZMod 2) :
    survivors S (Fin.cons w v) = kept (survivors S v) w := by
  ext y
  simp [survivors, kept, Fin.forall_fin_succ, and_left_comm, and_comm]

theorem new_row_outside_span {n : ℕ} {S : Finset (ι → ZMod 2)}
    {v : Fin n → ι → ZMod 2} {w : ι → ZMod 2} (hn : (survivors S v).Nonempty)
    (hh : (kept (survivors S v) w).card ≤ (survivors S v).card / 2) :
    w ∉ Submodule.span (ZMod 2) (Set.range v) := by
  intro hw
  have he : kept (survivors S v) w = survivors S v := by
    apply Finset.filter_true_of_mem
    intro y hy
    have hy' : ∀ i, dotProduct (v i) y = 0 := (Finset.mem_filter.mp hy).2
    clear hh
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hy' i
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
    | smul k x _ hx => rw [smul_dotProduct,hx,smul_zero]
  rw [he] at hh
  have := Finset.card_pos.mpr hn
  omega

end
end PaperMath.ResidualChecks
