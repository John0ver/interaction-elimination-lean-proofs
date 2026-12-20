module

public import PaperMath.Common.CubicGeometry

/-! F.54. Restriction to an information set for a coordinate space
picks precisely the known positions. The weight on every other position
is one. The same weight vector works at every translate of the kernel. -/
@[expose] public section
namespace PaperMath.Cubic.Data
noncomputable section
open Fees FixedLesson LinearStageExecution CoordinateRecord
open scoped Classical
variable {a : ℕ} {ι ρ : Type*} [Fintype ι] (D : Data a ι ρ)

theorem dim (j : Fin 1) :
    BCH.dim (space D.job.M D.job.stage j) = h a := by
  rw [BCH.dim,OneBlock.identify,finrank_coordinateEquiv,show D.job.M = D.H from rfl,D.span,
    finrank_coordinateSpace]
  have hs := D.card_S
  generalize (D.S : Set ι) = U at hs ⊢
  exact Nat.card_eq_fintype_card.symm.trans hs

omit [Fintype ι] in
theorem zero_off {S : Set ι} {i : ι} (hi : i ∉ S) {x : ι → ZMod 2}
    (hx : x ∈ coordinateSpace S) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,rfl⟩ := hv
    exact Pi.single_eq_of_ne (show i ≠ u.val from fun e => hi (e.symm ▸ u.property)) _
  | zero => rfl
  | add x y _ _ hx hy => simp [hx,hy]
  | smul c x _ hx => simp [hx]

variable (C : D.job.Lifts) (j : Fin 1)

theorem known (k : Fin (BCH.dim (space D.job.M D.job.stage j))) :
    ((C j).a k).val ∈ D.S := by
  obtain ⟨x,hx⟩ := (C j).e.surjective (fun _ => 1)
  have ht : x.val ((C j).a k) = 1 := ((C j).restrict x k).symm.trans (congrFun hx k)
  have hs : space D.job.M D.job.stage j ≤
      (coordinateSpace (D.S : Set ι)).map (coordinateEquiv
        (OneBlock.loc D.job.stage j)).toLinearMap := by
    rw [OneBlock.identify,show D.job.M = D.H from rfl,D.span]
  have hm := hs x.property
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hm
  rw [← he] at ht
  by_contra h
  have hz := zero_off (S := (D.S : Set ι)) (i := ((C j).a k).val) h hy
  exact zero_ne_one (hz.symm.trans ht)

theorem range (i : OneBlock.Pos D.job.stage j) :
    i ∈ Set.range (C j).a ↔ i.val ∈ D.S := by
  have h := D.known C j
  let f : Fin (BCH.dim (space D.job.M D.job.stage j)) → D.S :=
    fun k => ⟨((C j).a k).val,h k⟩
  have hi : Function.Injective f :=
    fun _ _ he => (C j).a.injective (Subtype.ext (congrArg (fun i : D.S => i.val) he))
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Fintype.card_fin,Fintype.card_coe,D.size,D.dim]⟩
  constructor
  · rintro ⟨k,rfl⟩; exact h k
  · intro hm
    obtain ⟨k,hk⟩ := hb.surjective ⟨i.val,hm⟩
    exact ⟨k,Subtype.ext (congrArg (fun i : D.S => i.val) hk)⟩

theorem weight (i : OneBlock.Pos D.job.stage j) :
    (C j).weight i = if i.val ∈ D.S then (1:ℝ) / BCH.distance (h a) else 1 := by
  by_cases hi : i.val ∈ D.S
  · simp only [hi,↓reduceIte]
    obtain ⟨k,hk⟩ := (D.range C j i).mpr hi
    rw [← hk,BCH.Lift.weight,liftCertificateWeights_apply,D.dim]
  · simp only [hi,↓reduceIte]
    exact liftCertificateWeights_off _ _ (mt (D.range C j i).mp hi)

theorem translates (v : OneBlock.Pos D.job.stage j → ZMod 2) :
    IsCertificate v ((fun x => x + v) '' (orthogonal (C j).V :
      Set (OneBlock.Pos D.job.stage j → ZMod 2))) (C j).weight := by
  simpa only [zero_add] using (certificate_translate_iff 0 v _ _).mpr (C j).certificate

theorem check_cost :
    (BCH.dim (C j).V:ℝ) ≤ (s a:ℝ) ∧
    (BCH.dim (C j).V:ℝ) + certificateMass (C j).weight ≤ 2 * (s a:ℝ) := by
  have hh := (C j).check.cost
  have he := (C j).explicit_cost
  have hdim := D.dim j
  have hr : Fintype.card (OneBlock.Pos D.job.stage j) = R a :=
    (OneBlock.width D.job.stage j).trans D.width
  have hd : (R a:ℝ) - h a = s a := by
    rw [← Nat.cast_sub (show h a ≤ R a from Nat.sub_le _ _),missing]
  constructor
  · rw [(C j).rank]
    apply (le_add_of_nonneg_right (show 0 ≤ certificateMass (fun _ :
      Fin (BCH.dim (space D.job.M D.job.stage j)) => (1:ℝ) /
        BCH.distance (BCH.dim (space D.job.M D.job.stage j))) from
      Finset.sum_nonneg (fun _ _ => by positivity))).trans
    exact hh.trans (by rw [hdim]; exact (appendix_F52 D.high).2.2)
  · apply he.trans
    change (Fintype.card (OneBlock.Pos D.job.stage j):ℝ) - _ +
      4 * residualScale (Fintype.card (OneBlock.Pos D.job.stage j)) ≤ _
    rw [hr,hdim,hd]
    linarith only [scale_le D.high]

theorem charges :
    LinearStageExecution.size (D.job.checkFamily C) ≤ (s a:ℝ) ∧
    (∑ k, linearObjective (D.job.checkFamily C k)) ≤ 2 * (s a:ℝ) := by
  rw [LinearStageExecution.size,Finset.univ_unique,Finset.sum_singleton,Finset.sum_singleton]
  exact ⟨(D.check_cost C default).1,(add_le_add le_rfl
    (tau_le_certificate (C default).certificate)).trans (D.check_cost C default).2⟩

end
end PaperMath.Cubic.Data
