module

public import PaperMath.Common.FeeWorkflow
public import PaperMath.Common.AcquisitionRatio

/-! Bounded price windows after H.10. The policy class here is any
nonempty set of nonnegative pairs of expected-count profiles. Membership
and the underlying observation laws do not depend on the prices. -/
@[expose] public section
namespace PaperMath.Fees.PriceWindow
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] {L γ w a b : ℝ}

def t (L : ℝ) := ⌈L / Real.log 2⌉₊
def reference (γ L : ℝ) := γ / t L

theorem rational (g : ℚ) (L : ℝ) : reference g L = ((g / t L : ℚ) : ℝ) := by
  simp [reference]

theorem rounding (hl : 2 ≤ L) :
    L ≤ t L ∧ (t L:ℝ) ≤ 2*L ∧ 0 < (t L:ℝ) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < L := by linarith
  have ht := Nat.le_ceil (L / Real.log 2)
  have hv := Nat.ceil_lt_add_one (div_nonneg hp.le h.le)
  have h1 : L ≤ (t L:ℝ) := le_trans ((le_div_iff₀ h).mpr
    (by nlinarith [Real.log_two_lt_d9])) ht
  refine ⟨h1,?_,hp.trans_le h1⟩
  exact hv.le.trans (by rw [← le_sub_iff_add_le,div_le_iff₀ h]; nlinarith [two_thirds_lt_log_two])

theorem balanced (hl : 2 ≤ L) (hg : 0 < γ) :
    0 < reference γ L ∧ γ / 2 ≤ reference γ L * L ∧
    reference γ L * L ≤ γ := by
  obtain ⟨ht,hu,hp⟩ := rounding hl
  rw [reference,div_mul_eq_mul_div,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨div_pos hg hp,by nlinarith,by nlinarith⟩

theorem relative (hl : 2 ≤ L) (hg : 0 < γ) (ha : 0 < a) (hb : a ≤ b)
    (hw : a ≤ w * L / γ ∧ w * L / γ ≤ b) :
    a * reference γ L ≤ w ∧ w ≤ 2*b * reference γ L := by
  obtain ⟨_,h1,h2⟩ := balanced hl hg
  have hp : 0 < L := by linarith
  have hq := (le_div_iff₀ hg).mp hw.1
  have hr := (div_le_iff₀ hg).mp hw.2
  refine ⟨le_of_mul_le_mul_right ?_ hp,le_of_mul_le_mul_right ?_ hp⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 ha.le).trans hq
  · nlinarith [mul_le_mul_of_nonneg_left h1 (ha.le.trans hb)]

structure Counts (ι : Type*) where
  paid : Profile ι
  queries : Profile ι
  paid_nonneg : ∀ x u, 0 ≤ paid x u
  queries_nonneg : ∀ x u, 0 ≤ queries x u

def bill (γ w : ℝ) (c : Counts ι) : Profile ι :=
  fun x u => γ * c.paid x u + w * c.queries x u

theorem total_nonneg (hg : 0 < γ) (hw : 0 < w) (c : Counts ι) :
    0 ≤ worst (bill γ w c) :=
  (add_nonneg (mul_nonneg hg.le (c.paid_nonneg 0 false))
    (mul_nonneg hw.le (c.queries_nonneg 0 false))).trans (le_worst (bill γ w c) 0 false)

theorem worst_change {d v : ℝ} (hd : 0 < d) (hg : γ ≤ d * γ) (hw : w ≤ d*v)
    (c : Counts ι) : worst (bill γ w c) ≤ d * worst (bill γ v c) := by
  apply (worst_le _).mpr
  intro x u
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_worst _ x u) hd.le)
  rw [bill,bill,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hg (c.paid_nonneg x u))
    (mul_le_mul_of_nonneg_right hw (c.queries_nonneg x u))

def cost (γ w : ℝ) (C : Set (Counts ι)) := optimum (bill γ w '' C)

theorem cost_change {d v : ℝ} (hd : 0 < d) (hg : 0 < γ)
    (hw : 0 < w) (hg' : γ ≤ d * γ) (hw' : w ≤ d*v)
    {C : Set (Counts ι)} (hc : C.Nonempty) :
    cost γ w C ≤ d * cost γ v C := by
  rw [mul_comm,← div_le_iff₀ hd]
  apply Fees.lower (hc.image _)
  rintro _ ⟨c,h,rfl⟩
  rw [div_le_iff₀ hd,mul_comm]
  apply le_trans _ (worst_change hd hg' hw' c)
  apply Fees.upper (a := 0) _ (Set.mem_image_of_mem (bill γ w) h)
  rintro _ ⟨q,_,rfl⟩
  exact total_nonneg hg hw q

theorem compare (hl : 2 ≤ L) (hg : 0 < γ) (ha : 0 < a) (hb : a ≤ b)
    (hw : a ≤ w * L / γ ∧ w * L / γ ≤ b) {C : Set (Counts ι)} (hc : C.Nonempty) :
    min 1 a * cost γ (reference γ L) C ≤ cost γ w C ∧
    cost γ w C ≤ max 1 (2*b) * cost γ (reference γ L) C := by
  have hv := (balanced hl hg).1
  obtain ⟨h1,h2⟩ := relative hl hg ha hb hw
  have hw0 := (mul_pos ha hv).trans_le h1
  have hd := lt_min (by norm_num : (0:ℝ)<1) ha
  have he : 0 < max 1 (2*b) := zero_lt_one.trans_le (le_max_left _ _)
  constructor
  · rw [← le_div_iff₀' hd,div_eq_inv_mul]
    apply cost_change (inv_pos.mpr hd) hg hv _ _ hc
    · rw [← div_eq_inv_mul,le_div_iff₀ hd]
      exact mul_le_of_le_one_right hg.le (min_le_left _ _)
    · rw [← div_eq_inv_mul,le_div_iff₀ hd,mul_comm]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le).trans h1
  · apply cost_change he hg hw0 _ _ hc
    · exact le_mul_of_one_le_left hg.le (le_max_left _ _)
    · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv.le)

end
end PaperMath.Fees.PriceWindow
