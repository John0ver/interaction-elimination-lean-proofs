module

public import PaperMath.Appendix.L1
public import PaperMath.Common.GraphRestrict
public import PaperMath.Common.GraphMean
public import PaperMath.Common.GraphWalk

/-! Lemma L.2. The ordered model is a uniform permutation of the labelled stubs. A successful sample can be pruned and renumbered to obtain a graph on exactly n vertices. No computational assumptions are used. -/
@[expose] public section
namespace PaperMath.Graph
noncomputable section
open scoped Classical
variable {n r : ℕ} {D : Matrix (Fin n) (Fin r) (ZMod 2)}


def HighGirth (D : Mat n r) (g : ℕ) : Prop :=
  Large n ∧ Promise D g ∧ Real.logb 14 n / 4 < (g:ℝ)

theorem matching_probability {ι : Type} {A : ι × Bool → Stub n}
    (ha : Function.Injective A) (I : Finset ι) (hn : 0 < n) (hi : 2*I.card ≤ n) :
    ((matchesOn A I).card:ℝ)/Fintype.card (Sample n) = 1/(pairDenom n I.card:ℝ) ∧
    1/(pairDenom n I.card:ℝ) ≤ 1/(4*(n:ℝ))^I.card := by
  have hp : (0:ℝ) < Fintype.card (Sample n) := by exact_mod_cast sample_pos n
  have hle : (4*(n:ℝ))^I.card ≤ pairDenom n I.card := by exact_mod_cast pairDenom_lower hi
  have hd : (0:ℝ) < pairDenom n I.card := lt_of_lt_of_le (by positivity) hle
  constructor
  · rw [div_eq_div_iff hp.ne' hd.ne',one_mul,mul_comm]
    exact_mod_cast matching_count ha I
  · exact one_div_le_one_div_of_le (by positivity) hle

theorem success_probability (h : Large n) :
    (1/2:ℝ) ≤ ((success n).card:ℝ)/Fintype.card (Sample n) := by
  have hp : (0:ℝ) < Fintype.card (Sample n) := by exact_mod_cast sample_pos n
  rw [div_le_div_iff₀ (by norm_num) hp,one_mul,mul_comm _ (2:ℝ)]
  exact_mod_cast success_count h

theorem edge_survival (h : Large n) {ω : Sample n} (hs : Z ω ≤ Nat.sqrt n) :
    ∃ E : Edges (4*n), LongEdges (sampleMat ω) (depth n) E ∧
      (∀ e ∈ E, ∃ S ⊆ E, Circuit (sampleMat ω) S ∧ e ∈ S) ∧
      4*n ≤ E.card + Nat.sqrt n + (n-1) ∧ dense n E.card := by
  obtain ⟨E,hl,hc,hb⟩ := prune (sample_multi ω) h.pos (depth n)
  have ha := h.sqrt_half
  unfold Z at hs
  exact ⟨E,hl,hc,by omega,by unfold dense; omega⟩

theorem success_graph (h : Large n) {ω : Sample n} (hs : Z ω ≤ Nat.sqrt n) :
    ∃ (E : Edges (4*n)) (g : ℕ), HighGirth (restrictEdges (sampleMat ω) E) g ∧
      4*n ≤ E.card + Nat.sqrt n + (n-1) := by
  obtain ⟨E,hl,hc,he,hd⟩ := edge_survival h hs
  have hb := restrict_noBridge hc
  have hp := h.pos
  have hr : 0 < E.card := by unfold dense at hd; omega
  obtain ⟨g,hg,hk⟩ := hl.restrict.girth hb hr
  have hi : (depth n:ℝ) + 1 ≤ (g:ℝ) := by exact_mod_cast (show depth n + 1 ≤ g from hk)
  exact ⟨E,g,⟨h,⟨hl.restrict.simple ((sample_multi ω).restrictEdges E)
    (le_trans (by decide) h.depth_low),(sample_bounded ω).restrictEdges E,hb,hd,hg⟩,
    (depth_lt n).trans_le hi⟩,he⟩

theorem appendix_L2 (hn : 14^16 ≤ n) :
    ∃ (r g : ℕ) (D : Mat n r), HighGirth D g := by
  obtain ⟨ω,hω⟩ := success_exists hn
  obtain ⟨E,g,hg,_⟩ := success_graph hn hω
  exact ⟨E.card,g,restrictEdges (sampleMat ω) E,hg⟩

end
end PaperMath.Graph
