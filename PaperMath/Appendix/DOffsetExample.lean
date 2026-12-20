module

public import PaperMath.Appendix.D1
public import PaperMath.Appendix.AExamples

/-! The finite mathematical data of the worked lesson with an unknown offset,
final PDF physical pages 39--40. Statistical execution is joined separately. -/
@[expose] public section
namespace PaperMath
namespace OffsetExample
open scoped Classical

def projection (z : BinaryWord 3) : BinaryWord 2 := ![z 0, z 1]
def record (a : ZMod 2) (z : BinaryWord 3) : BinaryWord 2 := ![z 0 + a, z 1 + a]
def encode (t : BinaryWord 2) : ZMod 2 := t 0 * t 1
def decode (ell a : ZMod 2) : Set (BinaryWord 3) := {z | encode (record a z) = ell}
def quotientCell : Set (BinaryWord 2) := {![0,0], ![0,1], ![1,0]}
def originalCell : Set (BinaryWord 3) := projection ⁻¹' quotientCell
def shift (a : ZMod 2) : BinaryWord 3 := ![a,a,0]
def projectionMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1,0,0; 0,1,0]

theorem projection_matrix_formula (z : BinaryWord 3) : projectionMatrix.mulVec z = projection z := by
  ext i
  fin_cases i <;> simp [projectionMatrix, projection, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem projection_rowSpace :
    rowSpace projectionMatrix = Submodule.span (ZMod 2) {![1,0,0], ![0,1,0]} := by
  unfold rowSpace
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert z
  decide

theorem projection_kernel :
    LinearMap.ker projectionMatrix.mulVecLin = Submodule.span (ZMod 2) {![0,0,1]} := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change projectionMatrix.mulVec z = 0 ↔ _
  rw [projection_matrix_formula]
  revert z
  decide

theorem originalCell_saturated :
    Saturated originalCell (LinearMap.ker projectionMatrix.mulVecLin) := by
  intro x hx v hv
  have hv0 : projection v = 0 := by
    change projectionMatrix.mulVec v = 0 at hv
    rwa [projection_matrix_formula] at hv
  have heq : projection (x + v) = projection x := by
    have hv1 : v 0 = 0 := congrFun hv0 0
    have hv2 : v 1 = 0 := congrFun hv0 1
    ext i
    fin_cases i <;> simp [projection, Pi.add_apply, hv1, hv2]
  change projection (x + v) ∈ quotientCell
  rw [heq]
  exact hx

theorem record_formula (a : ZMod 2) (z : BinaryWord 3) :
    record a z = projection z + ![a,a] := by
  ext i
  fin_cases i <;> rfl

theorem true_word_mem (a : ZMod 2) (z : BinaryWord 3) :
    z ∈ decode (encode (record a z)) a := rfl

theorem first_cover_cells :
    {t : BinaryWord 2 | encode t = 0} = quotientCell ∧
    {t : BinaryWord 2 | encode t = 1} = {![1,1]} := by
  constructor <;> ext t
  all_goals
    simp only [Set.mem_ofPred_eq, quotientCell, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert t
    decide

theorem quotient_translates_cover :
    quotientCell ∪ ((fun t : BinaryWord 2 => t + ![1,1]) '' quotientCell) = Set.univ := by
  ext t
  simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
  revert t
  simp only [quotientCell, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem decode_offset_image (ell a : ZMod 2) :
    decode ell a = projection ⁻¹' ((fun t : BinaryWord 2 => t + ![a,a]) ''
      {t : BinaryWord 2 | encode t = ell}) := by
  ext z
  simp only [decode, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
  revert ell a z
  decide

theorem index_is_nonlinear :
    ¬ ∃ f : (BinaryWord 2) →ₗ[ZMod 2] ZMod 2, ∀ t, f t = encode t := by
  rintro ⟨f, hf⟩
  have h := f.map_add (![1,0] : BinaryWord 2) ![0,1]
  rw [hf, hf, hf] at h
  norm_num [encode] at h

theorem decode_table :
    (∀ z, z ∈ decode 0 0 ↔ projection z ∈ quotientCell) ∧
    (∀ z, z ∈ decode 0 1 ↔ projection z ∈ ({![0,1], ![1,0], ![1,1]} : Set (BinaryWord 2))) ∧
    (∀ z, z ∈ decode 1 0 ↔ projection z = ![1,1]) ∧
    (∀ z, z ∈ decode 1 1 ↔ projection z = ![0,0]) := by
  simp only [decode, Set.mem_ofPred_eq, quotientCell, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem decode_toFinset (ell a : ZMod 2) [Fintype (decode ell a)] :
    (decode ell a).toFinset = Finset.univ.filter (fun z : BinaryWord 3 => encode (record a z) = ell) := by
  ext z
  rw [Set.mem_toFinset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem decode_cardinalities :
    (∀ a : ZMod 2, (decode 0 a).toFinset.card = 6) ∧
    (∀ a : ZMod 2, (decode 1 a).toFinset.card = 2) := by
  simp_rw [decode_toFinset]
  decide

theorem no_offset_decoder :
    ¬ ∃ f : BinaryWord 2 → ZMod 2, ∀ a z, f (record a z) = a := by
  rintro ⟨f, hf⟩
  have h0 := hf 0 ![0,0,0]
  have h1 := hf 1 ![1,1,0]
  norm_num [record] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

theorem no_current_coordinate_decoder (i : Fin 3) :
    ¬ ∃ f : BinaryWord 2 → ZMod 2, ∀ a z, f (record a z) = z i := by
  rintro ⟨f, hf⟩
  have h0 := hf 0 ![0,0,0]
  have h1 := hf 1 ![1,1,1]
  fin_cases i <;> norm_num [record] at h0 h1 <;> exact zero_ne_one (h0.symm.trans h1)

def certificateNat (ell a : ZMod 2) (z : BinaryWord 3) : Fin 3 → ℕ :=
  if ell = 1 then ![0,0,1]
  else if record a z = ![0,0] then ![1,1,1]
  else if (record a z) 0 = 0 then ![0,1,1] else ![1,0,1]

theorem certificateNat_feasible : ∀ ell a : ZMod 2, ∀ z y : BinaryWord 3,
    z ∈ decode ell a → y ∈ decode ell a → y ≠ z →
      1 ≤ ∑ i ∈ differingCoordinates z y, certificateNat ell a z i := by
  simp only [decode, Set.mem_ofPred_eq]
  decide

theorem certificateNat_mass : ∀ ell a : ZMod 2, ∀ z : BinaryWord 3,
    (∑ i, certificateNat ell a z i) ≤ 3 := by decide

theorem certificateNat_cap : ∀ ell a : ZMod 2, ∀ z : BinaryWord 3, ∀ i,
    certificateNat ell a z i ≤ 1 := by decide

theorem decode_not_subsingleton (ell a : ZMod 2) : ¬ (decode ell a).Subsingleton := by
  have h : ∀ ell a : ZMod 2, ¬ (decode ell a).Subsingleton := by
    simp only [Set.Subsingleton, decode, Set.mem_ofPred_eq]
    decide
  exact h ell a

theorem decoded_certificate (ell a : ZMod 2) (z : BinaryWord 3) (hz : z ∈ decode ell a) :
    IsCertificate z (decode ell a) (fun i => (certificateNat ell a z i : ℝ)) ∧
      certificateMass (fun i => (certificateNat ell a z i : ℝ)) ≤ 3 := by
  refine ⟨⟨fun i => Nat.cast_nonneg _, ?_⟩, ?_⟩
  · intro y hy hyz
    change (1 : ℝ) ≤ ∑ i ∈ differingCoordinates z y, (certificateNat ell a z i : ℝ)
    rw [← Nat.cast_sum]
    exact_mod_cast certificateNat_feasible ell a z y hz hy hyz
  · unfold certificateMass
    rw [← Nat.cast_sum]
    exact_mod_cast certificateNat_mass ell a z

theorem decoded_tau_le_three (ell a : ZMod 2) (z : BinaryWord 3) (hz : z ∈ decode ell a) :
    tau z (decode ell a) ≤ 3 := by
  obtain ⟨hc, hm⟩ := decoded_certificate ell a z hz
  exact (tau_le_certificate hc).trans hm

theorem concrete_wrong_proposal :
    record 1 ![1,0,1] = ![0,1] ∧ encode ![0,1] = 0 ∧
    (![1,0,1] : BinaryWord 3) ∈ decode 0 1 ∧
    (![0,1,1] : BinaryWord 3) ∈ decode 0 1 ∧
    (![0,1,1] : BinaryWord 3) + shift 1 = ![1,0,1] ∧
    certificateNat 0 1 ![0,1,1] = ![1,0,1] ∧
    differingCoordinates (![0,1,1] : BinaryWord 3) ![1,0,1] = {0,1} ∧
    (∑ i ∈ differingCoordinates (![0,1,1] : BinaryWord 3) ![1,0,1],
      certificateNat 0 1 ![0,1,1] i) = 1 := by
  simp only [decode, Set.mem_ofPred_eq]
  decide

theorem concrete_wrong_certificate_mass :
    certificateMass (fun i => (certificateNat 0 1 ![0,1,1] i : ℝ)) = 2 := by
  have h : certificateNat 0 1 ![0,1,1] = ![1,0,1] := by decide
  norm_num [h, certificateMass, Fin.sum_univ_succ]

end OffsetExample
end PaperMath
