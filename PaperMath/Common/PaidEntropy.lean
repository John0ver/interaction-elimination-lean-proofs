module

public import PaperMath.Common.PrefixCommunication
public import PaperMath.Common.FinitePrefixEntropy

/-! B.39 (PDF p. 31). The raw paid transcript may have arbitrary
boundaries. Mark each bit by 0, terminate with 1, and pay only the entropy
cost of that mathematical prefix code. -/
@[expose] public section
namespace PaperMath.TranscriptEntropy
noncomputable section
open PrefixCommunication FiniteConditioning
open scoped Classical
variable {α Ω : Type*} [Fintype α] [Fintype Ω]

def tag : List Bool → List Bool
  | [] => [true]
  | b :: w => false :: b :: tag w

theorem tag_length (w : List Bool) : (tag w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [tag,List.length_cons,ih]; omega

theorem tag_prefix (v w : List Bool) (h : tag v <+: tag w) : v = w := by
  obtain ⟨r,hr⟩ := h
  induction v generalizing w with
  | nil => cases w <;> simp_all [tag]
  | cons b v ih =>
    cases w with
    | nil => simp [tag] at hr
    | cons c w =>
      simp only [tag,List.cons_append,List.cons.injEq,true_and] at hr
      exact congrArg₂ List.cons hr.1 (ih w hr.2)

def codes (T : Ω → List Bool) : Finset (List Bool) := Finset.univ.image (fun x => tag (T x))

def label (T : Ω → List Bool) (x : Ω) : ↥(codes T) :=
  ⟨tag (T x),Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩

theorem label_eq (T : Ω → List Bool) (x y : Ω) :
    label T x = label T y ↔ T x = T y := by
  constructor
  · intro h
    apply tag_prefix
    exact ⟨[],(List.append_nil _).trans (congrArg Subtype.val h)⟩
  · intro h
    exact Subtype.ext (congrArg tag h)

theorem prefix_free (T : Ω → List Bool) :
    InformationTheory.IsPrefixFree (codes T : Set (List Bool)) := by
  intro v hv w hw h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
  exact congrArg tag (tag_prefix _ _ h)

theorem entropy_le_cross (p q : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hm : ∑ x, q x ≤ 1) :
    finiteEntropy p ≤ ∑ x, p x * (- Real.log (q x)) := by
  have h (x) : Real.negMulLog (p x) ≤ p x * (- Real.log (q x)) + (q x - p x) := by
    have ht := mass_log_ratio_le (hp x) zero_lt_one (hq x)
    rw [Real.log_one] at ht
    unfold Real.negMulLog
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,hs] at hh
  exact hh.trans (add_le_of_nonpos_right (sub_nonpos.mpr hm))

theorem appendix_B39 (T : Ω → List Bool) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    finiteEntropy (marginal p (label T)) ≤
      (2 * (∑ x, p x * (T x).length) + 1) * Real.log 2 := by
  let q := fun s : ↥(codes T) => (1/2 : ℝ)^s.val.length
  have hq : ∑ s, q s ≤ 1 := by
    have h := (prefix_free T).finsetSum_one_div_card_pow_length_le_one
    norm_num only [Fintype.card_bool,Nat.cast_ofNat] at h
    exact (Finset.sum_coe_sort (codes T) (fun w => (1/2:ℝ)^w.length)).le.trans h
  apply le_trans (entropy_le_cross _ q (marginal_nonneg hp _) ((marginal_sum p _).trans hs)
    (fun _ => by unfold q; positivity) hq)
  rw [marginal_expect]
  simp only [q,label,tag_length,log_half_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,neg_mul,neg_neg,← mul_assoc,← Finset.sum_mul]
  have he (x : Ω) : p x * (2 * (T x).length + 1 : ℝ) = 2 * (p x * (T x).length) + p x := by ring
  simp_rw [he, Finset.sum_add_distrib,← Finset.mul_sum,hs]
  exact le_rfl

end
end PaperMath.TranscriptEntropy
