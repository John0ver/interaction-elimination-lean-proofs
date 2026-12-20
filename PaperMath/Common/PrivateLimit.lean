module

public import PaperMath.Common.PrivateSingleton

/-! The cost to geometry ratio diverges for any family of singleton workflows with sublogarithmic confidence. The index filter and the record spaces may vary. -/
@[expose] public section
namespace PaperMath.Bridge.Private
noncomputable section
open scoped Classical
open Transcript Transcript.Protocol Observation Solo MeasureTheory


open Fees Filter Topology Design

variable {I : Type*} {l : Filter I} {α σ : I → Type*} [∀ i, Fintype (α i)] {m : I → ℕ}

theorem divergence (W : ∀ i, Workflow (α i) (σ i) (m i))
    (hm : ∀ᶠ i in l, (W i).M = 0)
    (hs : ∀ᶠ i in l, Function.Bijective (W i).stage)
    (he : ∀ᶠ i in l, (W i).δ ≤ 1/8)
    (hp : ∀ᶠ i in l, (W i).Matched)
    (ht : Tendsto (fun i => (W i).L / Real.log (Fintype.card (α i))) l (𝓝 0)) :
    Tendsto (fun i => (classes (W i)).ad / ((W i).γ * (W i).phi)) l atTop := by
  have hu : Tendsto (fun i => lowerPrice⁻¹ *
      ((W i).L / Real.log (Fintype.card (α i)))) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul lowerPrice⁻¹,?_⟩
    filter_upwards [he] with i h
    have hL : 0 < (W i).L := lt_of_lt_of_le (by norm_num) (Acquisition.log_eight (W i).δpos h)
    have hr := Real.log_pos (show (1:ℝ) < Fintype.card (α i) by
      exact_mod_cast (show 1 < Fintype.card (α i) by have := (W i).large; omega))
    exact mul_pos (inv_pos.mpr lowerPrice_pos) (div_pos hL hr)
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.comp hu)
  filter_upwards [hm,hs,he,hp] with i hM hS hE hP
  obtain ⟨hf,_,_,_,ha,_⟩ := singleton_ratio hM hS hE hP
  rw [Function.comp_apply,mul_inv,inv_inv,inv_div,hf]
  apply le_trans _ ha
  linarith only [lowerPrice_pos]

end
end PaperMath.Bridge.Private
