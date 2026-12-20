module

public import PaperMath.Common.ForestTree
public import PaperMath.Common.ForestMask
public import PaperMath.Common.ForestDescent

/-! N.12–N.16. The possible current words for a fixed expert record and fixed prefix form the exact translate of the component kernel. Count the local and global offsets. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open scoped Classical
open Masked


namespace Components
variable {m r q : ℕ} (T : Forest r q) (P : Mask m r (Fin (r-q)))

/-- Keep both the prefix and the expert's full record fixed. Exactly q
independent component shifts remain possible in the present block. -/
def currentWords (j : Fin m) (x : Pos m r → ZMod 2) : Set (Fin r → ZMod 2) :=
  {z | ∃ y, (records T.Q P).mulVec y = (records T.Q P).mulVec x ∧
      (∀ t : Pos m r, t.1 < j → y t = x t) ∧ ∀ i, y (j,i) = z i}

def translateBlock (j : Fin m) (x : Pos m r → ZMod 2) (b : Fin q → ZMod 2) :
    Fin r → ZMod 2 := (fun i => x (j,i)) + T.pull b

theorem all_offsets (j : Fin m) (x : Pos m r → ZMod 2) :
    T.currentWords P j x = Set.range (T.translateBlock j x) := by
  ext z
  constructor
  · rintro ⟨y,hy,hp,hz⟩
    have he : T.Q.mulVec (fun i => y (j,i)) = T.Q.mulVec (fun i => x (j,i)) := by
      funext k
      have h := remove_offset T.Q P j k y x (fun t ht => (hp t ht).symm)
      rw [hy,remove_offset T.Q P j k x x (fun _ _ => rfl)] at h
      exact h.symm
    have hw : (fun i => y (j,i)) - (fun i => x (j,i)) ∈ LinearMap.ker T.Q.mulVecLin := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact he
    rw [T.kernel] at hw
    obtain ⟨b,hb⟩ := hw
    refine ⟨b,?_⟩
    unfold translateBlock
    rw [hb,add_comm,sub_add_cancel]
    exact funext hz
  · rintro ⟨b,rfl⟩
    have hb : T.pull b ∈ orthogonal (rowSpace T.Q) := by
      rw [orthogonal_rowSpace,T.kernel]
      exact ⟨b,rfl⟩
    obtain ⟨v,hv,hp,hj⟩ := Masked.complete T.Q P T.rows j hb
    refine ⟨x+v,by rw [Matrix.mulVec_add,hv,add_zero],?_,?_⟩
    · exact fun t ht => by rw [Pi.add_apply,hp t ht,add_zero]
    · intro i
      rw [Pi.add_apply,hj]
      rfl

theorem local_count (j : Fin m) (x : Pos m r → ZMod 2) :
    (T.currentWords P j x).toFinset.card = 2^q := by
  have hi : Function.Injective (T.translateBlock j x) := by
    intro a b he
    exact T.injective (add_left_cancel he)
  have he : (T.currentWords P j x).toFinset = Finset.univ.image (T.translateBlock j x) := by
    ext z
    simp [T.all_offsets]
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem global_dim :
    Module.finrank (ZMod 2) (LinearMap.ker (records T.Q P).mulVecLin) = m*q := by
  have h := (records T.Q P).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change (records T.Q P).rank + _ = _ at h
  have hh := T.null P
  omega

theorem global_count :
    Fintype.card (LinearMap.ker (records T.Q P).mulVecLin) = 2^(m*q) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2),T.global_dim P,ZMod.card]

end Components

end
end PaperMath.Relational
