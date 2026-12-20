module

public import PaperMath.Common.RoundedFirst
public import PaperMath.Common.BridgeProduct

/-! F.7. Each stage uses a rational-score minimizer in the actual prefix decoder. Every decoded root admits an exact optimal rational certificate. -/
@[expose] public section
namespace PaperMath.Bridge.Rounded
noncomputable section
open scoped Classical
open Fees GeometricStageExecution RationalVertex
variable {ι ρ : Type*} [Fintype ι] {m : ℕ} (W : Workflow ι ρ m)

abbrev K (j : Fin m) := stageKnowledge (rowSpace W.M) W.stage j.val

structure Selected (W : Workflow ι ρ m) (j : Fin m) where
  cell : Set (Block W.stage j → ZMod 2)
  allowed : AdmissibleCell (K W j) cell
  optimal : ∀ D, AdmissibleCell (K W j) D → score cell ≤ score D
  lesson : StageRecordLesson W.M W.stage j
  width : (lesson.bits:ℝ) ≤ cellDeficit cell +
    Real.logb 2 ((stageWidth W.stage j:ℝ) + 1) + 3
  first : ∃ (Q : Matrix (Fin (Module.finrank (ZMod 2) (K W j))) (Block W.stage j) (ZMod 2))
    (rec : (ρ → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) (K W j)) → ZMod 2))
    (off : (ι → ZMod 2) → (Fin (Module.finrank (ZMod 2) (K W j)) → ZMod 2))
    (enc : (Fin (Module.finrank (ZMod 2) (K W j)) → ZMod 2) → (Fin lesson.bits → ZMod 2)),
    rowSpace Q = K W j ∧ FirstLabel Q cell enc ∧
    (∀ t, lesson.encode t = enc (rec t)) ∧
    (∀ t y, lesson.decode t y = offsetDecodedCell Q.mulVecLin enc t (off y)) ∧
    (∀ x, rec (W.M.mulVec x) = Q.mulVec (currentRestriction W.stage j.val x) + off x)
  shifted : ∀ t y, Shifted cell (lesson.decode t y)
  restricted : ∀ t y z, z ∈ lesson.decode t y →
    tau z (lesson.decode t y) ≤ 2 * meanCertificate cell

theorem selected (j : Fin m) : Nonempty (Selected W j) := by
  obtain ⟨Q,hQr,hQW,rec,off,hrec,hoff⟩ := exists_stage_record_matrix W.M W.stage j
  obtain ⟨C,ha,hm,B,hb,hu,enc,hfirst,hfit,hcert⟩ := first_lesson Q hQr (W.nonempty j)
  let dec := offsetDecodedCell Q.mulVecLin enc
  rw [hQW] at ha hm hu
  have hτ (t y z) (hz : z ∈ dec t (off y)) :
      tau z (dec t (off y)) ≤ 2 * meanCertificate C := (hcert t (off y)).bound z hz
  let D : StageRecordLesson W.M W.stage j := {
    bits := B
    encode := fun t => enc (rec t)
    decode := fun t y => dec t (off y)
    bit_bound := hu
    prefix_invariant := by
      intro label y y' hy
      rw [hoff y' y hy]
    contains := by
      intro x y hy
      rw [hrec,hoff x y hy]
      exact hfit _ _
    certificate_bound := fun t y z hz =>
      rounded_root (W.nonempty j) ha hm z _ (hτ t y z hz) }
  exact ⟨⟨C,ha,hm,D,hb,
    ⟨Q,rec,off,enc,hQW,hfirst,fun _ => rfl,fun _ _ => rfl,hrec⟩,
    fun t y => hcert t (off y),hτ⟩⟩

theorem root (j : Fin m) (S : Selected W j) (t y z) (hz : z ∈ S.lesson.decode t y) :
    ∃ v : Block W.stage j → ℚ,
      (fun i => (v i : ℝ)) ∈ cappedCertificateSet z (S.lesson.decode t y) ∧
      certificateMass (fun i => (v i : ℝ)) = tau z (S.lesson.decode t y) ∧
      certificateMass (fun i => (v i : ℝ)) ≤ 2 * geometricF (K W j) ∧
      certificateMass (fun i => (v i : ℝ)) ≤ 2 * meanCertificate S.cell := by
  obtain ⟨v,hv,he,_⟩ := exact_optimum z (S.lesson.decode t y)
  exact ⟨v,hv,he,he.trans_le (S.lesson.certificate_bound _ _ _ hz),
    he.trans_le (S.restricted _ _ _ hz)⟩

def chosen (j : Fin m) : Selected W j := Classical.choice (selected W j)
def lessons (j : Fin m) := (chosen W j).lesson

theorem length :
    ((∑ j, (lessons W j).bits : ℕ) : ℝ) ≤ 10 * W.phi := by
  rw [Nat.cast_sum,Workflow.phi,workflowPhi,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (lessons W j).bit_bound

end
end PaperMath.Bridge.Rounded
