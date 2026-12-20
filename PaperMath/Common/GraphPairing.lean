module

public import PaperMath.Common.GraphMatching

/-! L.5. The ordered sampling space induces the uniform law on all perfect matchings of labelled stubs. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}

/-- A perfect matching is the fixed-point-free involution on its labelled stubs. -/
def Pairing (p : Stub n → Stub n) : Prop :=
  Function.Involutive p ∧ ∀ a, p a ≠ a

theorem mate_pairing (ω : Sample n) : Pairing (mate ω) := ⟨mate_mate ω,mate_ne ω⟩

theorem Pairing.ordering {p : Stub n → Stub n} (hp : Pairing p) :
    ∃ ω : Sample n, mate ω = p := by
  let o := Fintype.equivFin (Stub n)
  let α := {a : Stub n // o a < o (p a)}
  let f : α × Bool → Stub n := fun b => if b.2 then p b.1.val else b.1.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨u,v⟩ h
      have ha : o a.val < o (p a.val) := a.property
      have hu : o u.val < o (p u.val) := u.property
      cases b <;> cases v <;> simp only [f,Bool.false_eq_true,ite_false,ite_true] at h
      · rw [Subtype.ext h]
      · rw [h,hp.1 u.val] at ha
        exact (not_lt_of_ge hu.le ha).elim
      · rw [← h,hp.1 a.val] at hu
        exact (not_lt_of_ge ha.le hu).elim
      · rw [Subtype.ext (hp.1.injective h)]
    · intro a
      rcases lt_or_gt_of_ne (show o a ≠ o (p a) from fun h => hp.2 a (o.injective h).symm) with h|h
      · exact ⟨(⟨a,h⟩,false),rfl⟩
      · have hh : o (p a) < o (p (p a)) := by rw [hp.1 a]; exact h
        exact ⟨(⟨p a,hh⟩,true),hp.1 a⟩
  let g := Equiv.ofBijective f hf
  have hc := (Fintype.card_congr g).trans (stub_card n)
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  let u : Fin (4*n) ≃ α := (Fintype.equivFinOfCardEq (show Fintype.card α = 4*n by omega)).symm
  let ω : Sample n := (u.prodCongr (Equiv.refl Bool)).trans g
  refine ⟨ω,?_⟩
  funext a
  obtain ⟨⟨i,b⟩,rfl⟩ := ω.surjective a
  rw [mate_slot]
  cases b
  · rfl
  · exact (hp.1 (u i).val).symm

theorem pairing_count {p : Stub n → Stub n} (hp : Pairing p) :
    pairDenom n (4*n) * (Finset.univ.filter (fun ω : Sample n => mate ω = p)).card =
      Fintype.card (Sample n) := by
  obtain ⟨a,rfl⟩ := hp.ordering
  have he : Finset.univ.filter (fun ω : Sample n => mate ω = mate a) =
      matchesOn a Finset.univ := by
    ext ω
    rw [Finset.mem_filter,mem_matches]
    constructor
    · rintro ⟨_,h⟩ i _
      rw [h,mate_slot]
      rfl
    · intro h
      refine ⟨Finset.mem_univ _,?_⟩
      funext u
      obtain ⟨⟨i,b⟩,rfl⟩ := a.surjective u
      rw [mate_slot]
      have hx := h i (Finset.mem_univ _)
      cases b
      · exact hx
      · change mate ω (a (i,true)) = a (i,false)
        rw [← hx,mate_mate]
  rw [he]
  simpa only [Finset.card_univ,Fintype.card_fin] using matching_count a.injective Finset.univ

theorem pairing_probability {p : Stub n → Stub n} (hp : Pairing p) :
    ((Finset.univ.filter (fun ω : Sample n => mate ω = p)).card:ℝ) /
      Fintype.card (Sample n) = 1 / (pairDenom n (4*n):ℝ) := by
  have h := pairing_count hp
  have hn := sample_pos n
  have hd : 0 < pairDenom n (4*n) := Nat.pos_of_ne_zero (fun h₀ => by
    rw [h₀,zero_mul] at h; omega)
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

end
end PaperMath.Graph
