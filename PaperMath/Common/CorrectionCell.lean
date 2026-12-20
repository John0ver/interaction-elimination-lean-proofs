module

public import PaperMath.Common.PowerChecks
public import PaperMath.Common.LinearStageLessons
public import PaperMath.Common.WordObservationLaw

/-! The geometry and finite syndrome decoder in Lemma J.1. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {t : ℕ}

abbrev Word (ι : Type*) := ι → ZMod 2

def Separated (H : Matrix ρ ι (ZMod 2)) (t : ℕ) : Prop :=
  ∀ x, x ≠ 0 → H.mulVec x = 0 → 2*t+1 ≤ (binarySupport x).card

def cell (H : Matrix ρ ι (ZMod 2)) (s : Word ρ) := {x | H.mulVec x = s}

theorem sub_support (x y : Word ι) : binarySupport (x-y) = differingCoordinates x y := by
  ext i
  simp [binarySupport,differingCoordinates,sub_eq_zero]

theorem weight_triangle (x y : Word ι) :
    (binarySupport (x-y)).card ≤ (binarySupport x).card + (binarySupport y).card := by
  apply le_trans _ (Finset.card_union_le (binarySupport x) (binarySupport y))
  apply Finset.card_le_card
  intro i
  simp [binarySupport,sub_eq_zero]
  grind

theorem unique_error (hs : Separated H t) (x y : Word ι) (h : H.mulVec x = H.mulVec y)
    (hx : (binarySupport x).card ≤ t) (hy : (binarySupport y).card ≤ t) : x = y := by
  by_contra hn
  have hw := hs (x-y) (sub_ne_zero.mpr hn) (by rw [Matrix.mulVec_sub,h,sub_self])
  have hu := weight_triangle x y
  omega

/-- Finite search among all low-weight words. The choice is unique
whenever the check matrix satisfies the distance hypothesis. -/
def candidates (H : Matrix ρ ι (ZMod 2)) (t : ℕ) (d : Word ρ) :=
  Finset.univ.filter fun e => H.mulVec e = d ∧ (binarySupport e).card ≤ t

def decode (H : Matrix ρ ι (ZMod 2)) (t : ℕ) (d : Word ρ) : Option (Word ι) :=
  if h : (candidates H t d).Nonempty then some h.choose else none

theorem decode_iff (hs : Separated H t) (d : Word ρ) (e : Word ι) :
    decode H t d = some e ↔ H.mulVec e = d ∧ (binarySupport e).card ≤ t := by
  have hm (v) : v ∈ candidates H t d ↔ H.mulVec v = d ∧ (binarySupport v).card ≤ t := by
    simp [candidates]
  rw [decode]
  split
  · rename_i h
    have hh := (hm _).mp h.choose_spec
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact hh
    · intro he
      exact unique_error hs _ _ (hh.1.trans he.1.symm) hh.2 he.2
  · rename_i h
    exact iff_of_false (by simp) (fun he => h ⟨e,(hm e).mpr he⟩)

theorem decode_none (d : Word ρ) :
    decode H t d = none ↔ ¬∃ e, H.mulVec e = d ∧ (binarySupport e).card ≤ t := by
  have hc : (candidates H t d).Nonempty ↔ ∃ e, H.mulVec e = d ∧ (binarySupport e).card ≤ t := by
    simp [Finset.Nonempty,candidates]
  rw [← hc,decode]
  split <;> simp_all

/-- The downstream verifier rejects a proposal outside the cell.
A failed decoding returns the uncorrected word, which is outside. -/
def propose (H : Matrix ρ ι (ZMod 2)) (t : ℕ) (s : Word ρ) (y : Word ι) :=
  y + (decode H t (s - H.mulVec y)).getD 0

theorem rejected (s : Word ρ) (y : Word ι)
    (h : decode H t (s - H.mulVec y) = none) : propose H t s y ∉ cell H s := by
  rw [propose,h,Option.getD_none,add_zero]
  intro hy
  change H.mulVec y = s at hy
  exact (decode_none _).mp h ⟨0,by simp [hy],by simp [binarySupport]⟩

theorem valid (hs : Separated H t) (s : Word ρ) (y e : Word ι)
    (h : decode H t (s - H.mulVec y) = some e) :
    propose H t s y ∈ cell H s ∧ (binarySupport e).card ≤ t := by
  obtain ⟨h1,h2⟩ := (decode_iff hs _ e).mp h
  refine ⟨?_,h2⟩
  change H.mulVec _ = s
  rw [propose,h,Option.getD_some,Matrix.mulVec_add,h1,add_sub_cancel]

theorem proposal_correct (hs : Separated H t) (s : Word ρ) (x y : Word ι)
    (hx : x ∈ cell H s) (hy : (differingCoordinates x y).card ≤ t) :
    propose H t s y = x := by
  have hh : decode H t (s - H.mulVec y) = some (x-y) :=
    (decode_iff hs _ _).mpr ⟨by rw [Matrix.mulVec_sub,show H.mulVec x = s from hx],
      by rw [sub_support]; exact hy⟩
  rw [propose,hh,Option.getD_some,add_sub_cancel]

theorem uniform_certificate (hs : Separated H t) (s : Word ρ) {x : Word ι}
    (hx : x ∈ cell H s) :
    IsCertificate x (cell H s) (fun _ => 1/((2*t+1:ℕ):ℝ)) := by
  refine ⟨fun _ => by positivity,?_⟩
  intro y hy hn
  have hw := hs (x-y) (sub_ne_zero.mpr (Ne.symm hn))
    (by rw [Matrix.mulVec_sub,show H.mulVec x = s from hx,show H.mulVec y = s from hy,sub_self])
  rw [sub_support] at hw
  rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hw

theorem uniform_tau (hs : Separated H t) (s : Word ρ) (x : Word ι)
    (hx : x ∈ cell H s) : tau x (cell H s) ≤ Fintype.card ι / ((2*t+1:ℕ):ℝ) := by
  simpa [certificateMass,div_eq_mul_inv] using tau_le_certificate (uniform_certificate hs s hx)

theorem nontrivial_width (hs : Separated H t) (s : Word ρ)
    (hd : ¬(cell H s).Subsingleton) : 2*t+1 ≤ Fintype.card ι := by
  obtain ⟨x,hx,y,hy,hn⟩ := Set.not_subsingleton_iff.mp hd
  exact (hs (x-y) (sub_ne_zero.mpr hn)
    (by rw [Matrix.mulVec_sub,show H.mulVec x = s from hx,show H.mulVec y = s from hy,sub_self])).trans
      (Finset.card_le_univ _)

end
end PaperMath.Correction
