module

public import PaperMath.Common.CorrectionCap
public import PaperMath.Common.CorrectedMajority

/-! A fixed binary lesson for a single block. The law of the finite test
is constrained to be the specified fresh-noise experiment, or an immediate
answer on a singleton. Neither the decoder nor the stopping rule takes
the truth as an argument. -/
@[expose] public section
namespace PaperMath.Correction
noncomputable section
open scoped Classical
open C2
universe u
variable {ι : Type u} [Fintype ι] {p : ι → ℝ} {δ w γ B C : ℝ} {h t : ℕ}

structure Test (ι : Type u) where
  Sample : Type u
  [finite : Fintype Sample]
  law : Word ι → Sample → ℝ
  output : Sample → Word ι
  calls : Sample → ℕ
  pos : ∀ x u, 0 ≤ law x u
  total : ∀ x, ∑ u, law x u = 1

attribute [instance] Test.finite

def immediate (z : Word ι) : Test ι where
  Sample := ULift.{u} Unit
  law := fun _ _ => 1
  output := fun _ => z
  calls := fun _ => 0
  pos := fun _ _ => le_rfl.trans zero_le_one
  total := fun _ => by simp

def fresh (H : Matrix (Fin h) ι (ZMod 2)) (t : ℕ) (s : Word (Fin h))
    (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
    (F : VerifierFamily (cell H s) p (height δ)) : Test ι where
  Sample := Run (propose H t s) (cell H s) (height δ) (sample (Fintype.card ι) t)
    (retries (Fintype.card ι)) (fallback (Fintype.card ι) δ)
  law := fun x => runLaw (propose H t s) F x _ _ _
  output := output (propose H t s) (cell H s) p (height δ) _ _ _
  calls := calls (propose H t s) (cell H s) p (height δ) _ _ _
  pos := fun x => runLaw_nonneg (propose H t s) F hp x _ _ _
  total := fun x => runLaw_sum (propose H t s) F hp x _ _ _

def Test.error (E : Test ι) (x : Word ι) :=
  ∑ u, E.law x u * if E.output u = x then 0 else 1

def Test.mean (E : Test ι) (x : Word ι) :=
  ∑ u, E.law x u * (E.calls u : ℝ)

def Realized (H : Matrix (Fin h) ι (ZMod 2)) (t : ℕ) (s : Word (Fin h))
    (p : ι → ℝ) (δ : ℝ) (E : Test ι) : Prop :=
  (∃ z, (∀ x ∈ cell H s, z = x) ∧ E = immediate z) ∨
  ∃ (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) (F : VerifierFamily (cell H s) p (height δ)),
    E = fresh H t s hp F

structure Lesson (ι : Type u) [Fintype ι] (p : ι → ℝ) (δ : ℝ) where
  bits : ℕ
  H : Matrix (Fin bits) ι (ZMod 2)
  rank : H.rank = bits
  radius : ℕ
  test : Word (Fin bits) → Test ι
  realized : ∀ s, Realized H radius s p δ (test s)

namespace Lesson
variable (P : Lesson ι p δ)
def atWord (x : Word ι) := P.test (P.H.mulVec x)
def fee (w γ : ℝ) (x : Word ι) := γ * P.bits + w * (P.atWord x).mean x
def Capped (C : ℝ) : Prop := ∀ s u, ((P.test s).calls u:ℝ) ≤ C
def Reliable : Prop := ∀ x, (P.atWord x).error x ≤ δ
def Bounded (w γ B : ℝ) : Prop := ∀ x, P.fee w γ x ≤ B
end Lesson

theorem label_nonempty (H : Matrix (Fin h) ι (ZMod 2)) (hr : H.rank = h)
    (s : Word (Fin h)) : (cell H s).Nonempty := by
  have htop : LinearMap.range H.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; exact hr)
  have hs : s ∈ LinearMap.range H.mulVecLin := by rw [htop]; trivial
  exact hs

theorem exact_test {H : Matrix (Fin h) ι (ZMod 2)} (s : Word (Fin h))
    {z : Word ι} (hz : ∀ x ∈ cell H s, z = x)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    Realized H t s p δ (immediate z) ∧
    (∀ u, ((immediate z).calls u:ℝ) ≤ C) ∧
    ∀ x ∈ cell H s, (immediate z).error x ≤ δ ∧ (immediate z).mean x ≤ B := by
  refine ⟨Or.inl ⟨z,hz,rfl⟩,fun _ => by simpa [immediate] using hc,?_⟩
  intro x hx
  simp [Test.error,Test.mean,immediate,hz x hx,hd,hb]

end
end PaperMath.Correction
