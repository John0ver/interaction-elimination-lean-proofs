module

public import PaperMath.Common.CalibrationWorkflow
public import PaperMath.Common.CubicCheck

/-! Selecting information coordinates in a revealed batch necessarily
selects the given h positions. This identifies the translated weights
of the actual BCH lesson, including the s omitted positions. -/
@[expose] public section
namespace PaperMath.Calibration.Reveal
noncomputable section
open FixedLesson
open scoped Classical
variable {m r : ℕ} {γ : ℝ} (B : BCH.Setup m r γ)
  (P : Mask m r (h r)) (D : (work B P).Lifts) (j : Fin m)

abbrev V := space (work B P).M stage j.succ

theorem identify :
    V B P j = (coordinateSpace (S r)).map (coordinateEquiv (coord r j).symm).toLinearMap := by
  change stageKnowledge (rowSpace (records (Q r) P (even (Q r) P))) stage j.succ.val = _
  rw [knowledge _ _ _ (Q_independent r),succ_space,reindex,Q_span]

theorem dim : BCH.dim (V B P j) = h r := by
  rw [BCH.dim,identify,finrank_coordinateEquiv,finrank_coordinateSpace,card_S]

theorem selected (k : Fin (BCH.dim (V B P j))) :
    coord r j ((D j.succ).a k) ∈ S r := by
  obtain ⟨x,hx⟩ := (D j.succ).e.surjective (fun _ => 1)
  have ht : x.val ((D j.succ).a k) = 1 :=
    ((D j.succ).restrict x k).symm.trans (congrFun hx k)
  let z : Block r j.succ → ZMod 2 := x.val
  change z ((D j.succ).a k) = 1 at ht
  have hm : z ∈ V B P j := x.property
  rw [identify] at hm
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hm
  rw [← he] at ht
  by_contra hn
  exact zero_ne_one ((Cubic.Data.zero_off hn hy).symm.trans ht)

theorem selected_iff (i : Block r j.succ) :
    i ∈ Set.range (D j.succ).a ↔ coord r j i ∈ S r := by
  let f : Fin (BCH.dim (V B P j)) → S r :=
    fun k => ⟨coord r j ((D j.succ).a k), selected B P D j k⟩
  have hi : Function.Injective f := fun _ _ he =>
    (D j.succ).a.injective ((coord r j).injective (congrArg Subtype.val he))
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Fintype.card_fin,card_S,dim]⟩
  constructor
  · rintro ⟨k,rfl⟩; exact selected B P D j k
  · intro hm
    obtain ⟨k,hk⟩ := hb.surjective ⟨coord r j i,hm⟩
    exact ⟨k,(coord r j).injective (congrArg Subtype.val hk)⟩

theorem weight (i : Block r j.succ) :
    (D j.succ).weight i = if coord r j i ∈ S r then (1:ℝ)/BCH.distance (h r) else 1 := by
  split_ifs with hi
  · obtain ⟨k,hk⟩ := (selected_iff B P D j i).mpr hi
    rw [← hk,BCH.Lift.weight,liftCertificateWeights_apply]
    change (1:ℝ)/BCH.distance (BCH.dim (V B P j)) = _
    rw [dim]
  · exact liftCertificateWeights_off _ _ (mt (selected_iff B P D j i).mp hi)

theorem translates (v : {i // ((work B P).stage i).val = j.succ.val} → ZMod 2) :
    IsCertificate v ((fun x => x + v) '' (orthogonal (D j.succ).V :
      Set ({i // ((work B P).stage i).val = j.succ.val} → ZMod 2))) (D j.succ).weight := by
  simpa only [zero_add] using (certificate_translate_iff 0 v _ _).mpr (D j.succ).certificate

end
end PaperMath.Calibration.Reveal
