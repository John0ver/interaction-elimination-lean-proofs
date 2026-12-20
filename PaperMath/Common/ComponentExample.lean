module

public import PaperMath.Common.ComponentRecords
public import PaperMath.Common.ComponentCount

/-! A concrete balanced choice for each r. The components are the
residue classes modulo q, with consecutive vertices in each class
joined. Existence is independent of the estimates for arbitrary forests. -/
@[expose] public section
namespace PaperMath.Relational
noncomputable section
open scoped Classical
variable {r q : ℕ}

namespace Chains

def label (hq : 1 ≤ q) (i : Fin r) : Fin q := ⟨i.val % q,Nat.mod_lt _ hq⟩
def first (hr : q ≤ r) (k : Fin q) : Fin r := ⟨k.val,k.isLt.trans_le hr⟩
def tail (e : Fin (r-q)) : Fin r := ⟨e.val,by omega⟩
def head (e : Fin (r-q)) : Fin r := ⟨e.val + q,by omega⟩

variable (hq : 1 ≤ q) (hr : q ≤ r)

theorem first_label (k : Fin q) : label hq (first hr k) = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

abbrev Path (r q : ℕ) := Relation.EqvGen (fun x y : Fin r =>
  ∃ e : Fin (r-q), tail (r := r) (q := q) e = x ∧ head (r := r) (q := q) e = y)

theorem path (i : Fin r) : Path r q i (first hr (label hq i)) := by
  by_cases h : i.val < q
  · have he : first hr (label hq i) = i := Fin.ext (Nat.mod_eq_of_lt h)
    rw [he]
    exact .refl _
  · let e : Fin (r-q) := ⟨i.val - q,by omega⟩
    have he : head e = i := Fin.ext (Nat.sub_add_cancel (by omega))
    have ht : label hq (tail e) = label hq i :=
      Fin.ext (Nat.mod_eq_sub_mod (show i.val ≥ q by omega)).symm
    rw [← ht]
    exact .trans _ (tail e) _ (.symm _ _ (.rel _ _ ⟨e,rfl,he⟩)) (path (tail e))
termination_by i.val
decreasing_by change i.val - q < i.val; omega

def forest (hq : 1 ≤ q) (hr : q ≤ r) : Forest r q where
  part := label hq
  onto k := ⟨first hr k,first_label hq hr k⟩
  left := tail
  right := head
  internal e := Fin.ext (Nat.add_mod_right e.val q).symm
  connected i j he := by
    have hi := path hq hr i
    rw [he] at hi
    exact .trans _ _ _ hi (.symm _ _ (path hq hr j))

def fiber (f : Fin r → Fin q) (k : Fin q) := Finset.univ.filter fun i => f i = k

def prev (hr : q ≤ r) (b : Fin q) (i : Fin r) : Fin r :=
  if h : b.val + q * (i.val / q - 1) < r then ⟨_,h⟩ else first hr b

theorem prev_spec (a b : Fin q) (i : Fin r)
    (hi : i ∈ (fiber (label hq) a).erase (first hr a)) :
    label hq (prev hr b i) = b ∧ (prev hr b i).val + a.val + q = b.val + i.val := by
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
  have he : i.val % q = a.val := congrArg Fin.val (Finset.mem_filter.mp hm).2
  have ha := Nat.mod_add_div i.val q
  rw [he] at ha
  have hen : i.val ≠ a.val := fun e => hne (Fin.ext e)
  have hd : q ≤ i.val := by
    by_contra! h
    exact hen ((Nat.mod_eq_of_lt h).symm.trans he)
  have hd' : 0 < i.val/q := Nat.div_pos hd hq
  have hx : q ≤ q * (i.val/q) := Nat.le_mul_of_pos_right _ hd'
  have hl : b.val + q * (i.val / q - 1) < r := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  simp only [prev,hl,↓reduceDIte]
  constructor
  · apply Fin.ext
    change (b.val + q * (i.val / q - 1)) % q = b.val
    simp [Nat.add_mod,Nat.mod_eq_of_lt b.isLt]
  · rw [Nat.mul_sub,Nat.mul_one]
    omega

theorem balanced (a b : Fin q) :
    (fiber (forest hq hr).part a).card ≤ (fiber (forest hq hr).part b).card + 1 := by
  let s := fiber (label (r := r) hq) a
  have ha : first hr a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,first_label hq hr _⟩
  change s.card ≤ (fiber (label (r := r) hq) b).card + 1
  have hh : (s.erase (first hr a)).card ≤ (fiber (label (r := r) hq) b).card := by
    apply Finset.card_le_card_of_injOn (prev hr b)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(prev_spec hq hr a b i hi).1⟩
    · intro i hi j hj he
      have hi' := (prev_spec hq hr a b i hi).2
      have hj' := (prev_spec hq hr a b j hj).2
      rw [he] at hi'
      exact Fin.ext (by omega)
  rw [Finset.card_erase_add_one ha |>.symm]
  exact Nat.add_le_add_right hh _

end Chains

theorem balanced_exists (hw : 16 ≤ r) :
    ∃ T : Forest r (count r), ∀ a b, (Chains.fiber T.part a).card ≤
      (Chains.fiber T.part b).card + 1 :=
  ⟨Chains.forest (size hw).1 (size hw).2,Chains.balanced _ _⟩

end
end PaperMath.Relational
