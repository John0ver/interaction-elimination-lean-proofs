module

public import PaperMath.Common.CalibrationReveal

/-! F.2, deployment with literal transmission. Every missing coordinate
has its own majority. The other values are recovered from raw rows
and prior submissions. The call count stops after the first error. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal.Literal
noncomputable section
open scoped Classical
variable {m r : ℕ}

abbrev Missing (m r : ℕ) := Unit ⊕ (Fin m × ↥((S r)ᶜ : Set (Fin r)))

def loc : Missing m r → Pos m r
  | .inl _ => .inl ()
  | .inr (j,i) => .inr (j,i.val)

theorem count (hr : 64 ≤ r) : Fintype.card (Missing m r) = 1 + m * s r := by
  unfold Missing
  rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_compl_set,card_S,Fintype.card_fin,(half hr).2.2]

theorem loc_injective : Function.Injective (loc (m := m) (r := r)) := by
  rintro (_|⟨j,i⟩) (_|⟨k,u⟩) he <;> simp [loc] at *
  exact ⟨he.1,Subtype.ext he.2⟩

variable (P : Mask m r (h r))
abbrev A := records (Q r) P (even (Q r) P)

def key {i : Fin r} (hi : i ∈ S r) : Fin (h r) := Classical.choose hi

theorem key_eq {i : Fin r} (hi : i ∈ S r) : firstCoords r (key hi) = i :=
  Classical.choose_spec hi

def readout (z : Rows m (h r) → ZMod 2) (g : Missing m r → ZMod 2)
    (y : Pos m r → ZMod 2) : Pos m r → ZMod 2
  | .inl _ => g (.inl ())
  | .inr (j,i) =>
    if hi : i ∈ S r then z ⟨j,key hi⟩ -
      pastContribution stage j.succ.val ((A P).row ⟨j,key hi⟩) y
    else g (.inr (j,⟨i,hi⟩))

theorem step (x y : Pos m r → ZMod 2) (i : Pos m r)
    (hy : ∀ t, (stage t).val < (stage i).val → y t = x t) :
    readout P ((A P).mulVec x) (x ∘ loc) y i = x i := by
  obtain _|⟨j,i⟩ := i
  · rfl
  · simp only [readout]
    split_ifs with hi
    · have hd := decode P (even (Q r) P) x y j (key hi) hy
      rw [key_eq] at hd
      exact hd
    · rfl

def run (z : Rows m (h r) → ZMod 2) (g : Missing m r → ZMod 2) :
    ℕ → Pos m r → ZMod 2
  | 0 => 0
  | n+1 => fun i => if (stage i).val = n then readout P z g (run z g n) i else run z g n i

def correct (x : Pos m r → ZMod 2) (g : Missing m r → ZMod 2) (i : Pos m r) :=
  run P ((A P).mulVec x) g ((stage i).val+1) i = x i

def before (x : Pos m r → ZMod 2) (g : Missing m r → ZMod 2) (j : Fin (m+1)) :=
  ∀ i, stage i < j → correct P x g i

def calls (n : ℕ) (x : Pos m r → ZMod 2) (g : Missing m r → ZMod 2) :=
  ∑ i : Missing m r, if before P x g (stage (loc i)) then n else 0

theorem recovered (x : Pos m r → ZMod 2) (k : ℕ) :
    ∀ i, (stage i).val < k → run P ((A P).mulVec x) (x ∘ loc) k i = x i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [run]
    split_ifs with he
    · exact step P x _ i (fun t ht => ih t (ht.trans_eq he))
    · exact ih i (by omega)

theorem succeeds (x : Pos m r → ZMod 2) :
    ∀ i, correct P x (x ∘ loc) i :=
  fun i => recovered P x _ i (Nat.lt_succ_self _)

theorem cap (n : ℕ) (x : Pos m r → ZMod 2) (g : Missing m r → ZMod 2) :
    calls P n x g ≤ Fintype.card (Missing m r) * n := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ : Missing m r => n) (fun i _ => ?_))
  · simp
  · split_ifs <;> omega

end
end PaperMath.Calibration.Reveal.Literal
