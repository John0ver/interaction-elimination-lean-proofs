module

public import PaperMath.Common.CalibrationReveal

/-! F.6. The dense two-batch example and the precise future correction
required to keep the same expert record. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal.Dense
noncomputable section
open scoped Classical
variable {r : ℕ}

def mask (r : ℕ) : Mask 2 r (h r) := fun _ _ _ => 1
def A (r : ℕ) := records (Q r) (mask r) 1

theorem appendix_F6 (x : Pos 2 r → ZMod 2) (k : Fin (h r)) :
    (A r).mulVec x ⟨0,k⟩ = x (.inr (0,firstCoords r k)) + x (.inl ()) ∧
    (A r).mulVec x ⟨1,k⟩ = x (.inr (1,firstCoords r k)) +
      (x (.inl ()) + ∑ i : Fin r, x (.inr (0,i))) := by
  unfold A
  rw [separate,separate]
  simp [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    Masked.records,Q,mask,Pi.single_apply,ite_mul,add_comm,add_assoc]

theorem all_even (hr : Even r) : (1 : Coeff 2 (h r)) = even (Q r) (mask r) := by
  apply (parity_iff _ _ _).mp
  change (A r).mulVec 1 = 0
  have hc : (r:ZMod 2) = 0 := by
    obtain ⟨a,ha⟩ := hr
    rw [ha,Nat.cast_add]
    exact (show ∀ t : ZMod 2, t+t=0 by decide) _
  have h2 : (1:ZMod 2)+1=0 := by decide
  funext ⟨j,k⟩
  fin_cases j
  · exact (appendix_F6 1 k).1.trans h2
  · apply (appendix_F6 1 k).2.trans
    simp [hc,h2]

def delta (u : Fin r) : Pos 2 r → ZMod 2
  | .inl _ => 0
  | .inr (j,i) => if j = 0 then if i = u then 1 else 0 else if i ∈ S r then 1 else 0

def uncompensated (u : Fin r) : Pos 2 r → ZMod 2 :=
  fun i => if i = .inr (0,u) then 1 else 0

theorem witness (u : Fin r) (hu : u ∉ S r) (x : Pos 2 r → ZMod 2) :
    delta u (.inl ()) = 0 ∧ delta u (.inr (0,u)) = 1 ∧
    (∀ i, delta u (.inr (1,i)) = if i ∈ S r then 1 else 0) ∧
    (A r).mulVec (x + delta u) = (A r).mulVec x := by
  refine ⟨rfl,by simp [delta],fun i => by simp [delta],?_⟩
  rw [Matrix.mulVec_add]
  apply add_eq_left.mpr
  funext ⟨j,k⟩
  have hm : firstCoords r k ∈ S r := ⟨k,rfl⟩
  have hn : firstCoords r k ≠ u := fun e => hu (e ▸ hm)
  fin_cases j
  · apply (appendix_F6 (delta u) k).1.trans
    simp [delta,hn]
  · apply (appendix_F6 (delta u) k).2.trans
    simp [delta,hm,show (1:ZMod 2)+1=0 by decide]

theorem future_needed (u : Fin r) (x : Pos 2 r → ZMod 2) (hr : 64 ≤ r) :
    (A r).mulVec (x + uncompensated u) ≠ (A r).mulVec x := by
  have hh := (half hr).2.1
  let k : Fin (h r) := ⟨0,by omega⟩
  rw [Matrix.mulVec_add]
  intro he
  have hz := congrFun (add_eq_left.mp he) ⟨1,k⟩
  rw [(appendix_F6 _ k).2] at hz
  simp [uncompensated] at hz

end
end PaperMath.Calibration.Reveal.Dense
