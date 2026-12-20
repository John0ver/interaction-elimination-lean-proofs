module

public import PaperMath.Common.ResidualHalf

/-! Lemma K.1. Independence at each successive halving, number of rows and the final kernel. -/
@[expose] public section
namespace PaperMath.ResidualChecks
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- Rows in reverse chronological order. Each extension must remove at
least half of a nonempty set. No extension is allowed after extinction. -/
inductive Halves (W : Submodule (ZMod 2) (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    {n : ℕ} → (Fin n → ι → ZMod 2) → Prop where
  | nil : Halves W S (fun _ : Fin 0 => 0)
  | add {n : ℕ} {v : Fin n → ι → ZMod 2} {w : ι → ZMod 2} :
    Halves W S v → w ∈ W → (survivors S v).Nonempty →
    (kept (survivors S v) w).card ≤ (survivors S v).card / 2 →
    Halves W S (Fin.cons w v)

variable {W : Submodule (ZMod 2) (ι → ZMod 2)} {S : Finset (ι → ZMod 2)}

theorem Halves.independent {n : ℕ} {v : Fin n → ι → ZMod 2} (h : Halves W S v) :
    LinearIndependent (ZMod 2) v ∧ Submodule.span (ZMod 2) (Set.range v) ≤ W := by
  induction h with
  | nil =>
    exact ⟨Fintype.linearIndependent_iff.mpr (fun _ _ i => Fin.elim0 i), by simp⟩
  | @add n v w _ hw hn hh ih =>
    refine ⟨ih.1.finCons (new_row_outside_span hn hh),Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hw
    · simpa using ih.2 (Submodule.subset_span (show v j ∈ Set.range v from ⟨j,rfl⟩))

theorem halves_extend (hS : ∀ y ∈ S, y ∉ orthogonal W) (k : ℕ)
    {n : ℕ} {v : Fin n → ι → ZMod 2} (h : Halves W S v)
    (hc : (survivors S v).card < 2^k) :
    ∃ b : ℕ, ∃ u : Fin b → ι → ZMod 2,
      b ≤ n+k ∧ Halves W S u ∧ survivors S u = ∅ := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hc
    exact ⟨n,v,le_rfl,h,Finset.card_eq_zero.mp (by omega)⟩
  | succ k ih =>
    by_cases hn : (survivors S v).Nonempty
    · obtain ⟨w,hw,hh⟩ := exists_half_row W (survivors S v)
        (fun y hy => hS y (Finset.mem_filter.mp hy).1)
      have hnew : (survivors S (Fin.cons w v)).card < 2^k := by
        rw [survivors_cons]
        rw [pow_succ] at hc
        omega
      obtain ⟨b,u,hb,hu,he⟩ := ih (h.add hw hn hh) hnew
      exact ⟨b,u,by omega,hu,he⟩
    · exact ⟨n,v,by omega,h,Finset.not_nonempty_iff_eq_empty.mp hn⟩

/-- The logarithmic bound also applies to the empty forbidden set, with zero rows. -/
theorem halves_matrix (hS : ∀ y ∈ S, y ∉ orthogonal W) :
    ∃ b : ℕ, ∃ H : Matrix (Fin b) ι (ZMod 2),
      Halves W S H.row ∧ LinearIndependent (ZMod 2) H.row ∧ rowSpace H ≤ W ∧
      H.rank = b ∧ b ≤ Module.finrank (ZMod 2) W ∧ b ≤ Nat.clog 2 (S.card+1) ∧
      ∀ y ∈ S, y ∉ LinearMap.ker H.mulVecLin := by
  have hc : (survivors S (fun _ : Fin 0 => 0)).card < 2^Nat.clog 2 (S.card+1) := by
    have he : survivors S (fun _ : Fin 0 => 0) = S := by simp [survivors]
    rw [he]
    exact Nat.le_pow_clog (by decide : 1 < 2) (S.card+1)
  obtain ⟨b,v,hb,hv,he⟩ := halves_extend hS _ .nil hc
  let H : Matrix (Fin b) ι (ZMod 2) := Matrix.of v
  obtain ⟨hi,hvW⟩ := hv.independent
  have hr : H.rank = b := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card (show LinearIndependent (ZMod 2) H.row from hi),
      Fintype.card_fin]
  have hd := Submodule.finrank_mono hvW
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hd
  refine ⟨b,H,hv,hi,hvW,hr,hd,by simpa using hb,?_⟩
  intro y hy hy0
  have hmem : y ∈ survivors S v := Finset.mem_filter.mpr
    ⟨hy, fun i => congrFun (LinearMap.mem_ker.mp hy0) i⟩
  rw [he] at hmem
  exact Finset.notMem_empty y hmem

end
end PaperMath.ResidualChecks
