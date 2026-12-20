module

public import PaperMath.Common.VertexDirection

/-! Full rank of the tight rational rows gives both a basis of
active constraints and exact rational coordinates of the optimizer. -/
@[expose] public section
namespace PaperMath.RationalVertex
noncomputable section
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {A : κ → ι → ℚ} {b : κ → ℚ} {x : ι → ℝ}

theorem cast_indicator (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : ℚ):ℝ) = if p then 1 else 0 := by split <;> simp

omit [Fintype κ] in
theorem rational_point (hf : Submodule.span ℚ (active A b x) = ⊤) :
    ∃ v : ι → ℚ, ∀ i, x i = v i := by
  have h (u) (hu : u ∈ Submodule.span ℚ (active A b x)) :
      ∃ c : ℚ, dot u x = c := by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl,hk⟩ := hz
      exact ⟨b k,hk.symm⟩
    | zero => exact ⟨0,by simp [dot]⟩
    | add z y _ _ hz hy =>
      obtain ⟨c,hc⟩ := hz
      obtain ⟨d,hd⟩ := hy
      exact ⟨c+d,by rw [Rat.cast_add,← hc,← hd]; simp [dot,add_mul,Finset.sum_add_distrib]⟩
    | smul a z _ hz =>
      obtain ⟨c,hc⟩ := hz
      exact ⟨a*c,by rw [Rat.cast_mul,← hc]; simp [dot,mul_assoc,Finset.mul_sum]⟩
  have hx (i : ι) : ∃ c : ℚ, x i = c := by
    obtain ⟨c,hc⟩ := h (Pi.single i 1) (by rw [hf]; exact Submodule.mem_top)
    exact ⟨c,by simpa [dot,Pi.single_apply,cast_indicator,ite_mul] using hc⟩
  choose v hv using hx
  exact ⟨v,hv⟩

theorem basis (hf : Submodule.span ℚ (active A b x) = ⊤) :
    ∃ B : Module.Basis ι ℚ (ι → ℚ), ∀ i, B i ∈ active A b x := by
  obtain ⟨s,hsub,hspan,hlin⟩ := exists_linearIndependent ℚ (active A b x)
  have hs : s.Finite := (Set.finite_range A).subset (by
    intro u hu
    obtain ⟨k,hk,_⟩ := hsub hu
    exact ⟨k,hk⟩)
  let : Fintype s := hs.fintype
  let B := Module.Basis.mk hlin (by rw [Subtype.range_coe,hspan,hf])
  have hh := Module.finrank_eq_card_basis B
  rw [Module.finrank_pi] at hh
  let e := Fintype.equivOfCardEq hh.symm
  refine ⟨B.reindex e,fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  simpa only [B,Module.Basis.mk_apply] using hsub (e.symm i).property

end
end PaperMath.RationalVertex
