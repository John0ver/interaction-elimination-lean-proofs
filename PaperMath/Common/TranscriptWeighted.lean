module

public import PaperMath.Common.TranscriptBounds
public import PaperMath.Common.TranscriptIntermediate

/-! Pointwise comparison of arbitrary original tapes at a prescribed stage.
The inductive weight stops at the earlier of an abandonment and a submission.
On the source side a later successful continuation is bounded by its total
mass. This comparison is valid before averaging either tape. -/
@[expose] public section
namespace PaperMath.Transcript.Protocol
noncomputable section
open scoped Classical
variable {ι β T A E : Type*}

/-- The retained value is zero off the chosen successful event. -/
def retained (D : ι → Bool) (keep : History β → Prop) (u : β) :
    Option (PrefixTrace ι β) → ℝ
  | some (.chosen v H obs) =>
    if v = u ∧ keep H then (1/7 : ℝ) ^ tally D obs else 0
  | _ => 0

theorem retained_bounds (D : ι → Bool) (keep : History β → Prop) (u : β)
    (b : Option (PrefixTrace ι β)) :
    0 ≤ retained D keep u b ∧ retained D keep u b ≤ 1 := by
  cases b with
  | none => simp [retained]
  | some b =>
    cases b with
    | pending => simp [retained]
    | chosen v H obs =>
      simp only [retained]
      split
      · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      · norm_num

theorem prefixLoss_le_one (truth : β) (b : Option (PrefixAnswer β)) :
    prefixLoss truth b ≤ 1 := by
  cases b with
  | none => simp [prefixLoss]
  | some b =>
    cases b with
    | pending => simp [prefixLoss]
    | chosen v => simp only [prefixLoss]; split <;> norm_num

/-- A changed response contributes at least the reciprocal likelihood factor.
Counting an extra queried coordinate can only weaken this inequality. -/
theorem response_tally_bound {p : ℝ} (hp : 1/8 ≤ p) (hp' : p ≤ 3/8)
    (x y b d : Bool) (h : x ≠ y → d = true) :
    responseMass p x b * (1/7 : ℝ) ^ (if d then 1 else 0 : ℕ) ≤ responseMass p y b := by
  by_cases he : x = y
  · subst y
    exact mul_le_of_le_one_right (responseMass_nonneg (by linarith) (by linarith) x b)
      (pow_le_one₀ (by norm_num) (by norm_num))
  · simpa only [h he, ite_true, he, ite_false, mul_comm] using
      responseMass_likelihood hp hp' x y b

namespace Rules

/-- A change in the expert's record or tape must preserve all prescribed
paid expert bits along the retained source scripts. Abandonment may differ. -/
def Matches (P : Rules ι β T A E) (tx ty : T) (ex ey : E) (keep : History β → Prop)
    (H : History β) : Prop :=
  ∀ tail, P.Compatible tx ex H tail → keep (H ++ tail) → P.Compatible ty ey H tail

/-- Every potentially changed observation before the target is tallied. -/
def Covers (P : Rules ι β T A E) (j : ℕ) (x y D : ι → Bool) : Prop :=
  ∀ H i, completed H ≤ j → P.allowed H i = true → x i ≠ y i → D i = true

theorem matches_next (P : Rules ι β T A E) (tx ty : T) (ex ey : E)
    (keep : History β → Prop) (H : History β) (hm : P.Matches tx ty ex ey keep H)
    (ev : PublicEvent β) (hx : P.Compatible tx ex H [ev]) :
    P.Matches tx ty ex ey keep (H ++ [ev]) := by
  intro tail h k
  have h' : P.Compatible tx ex H (ev :: tail) := by
    cases ev with
    | submitted b => exact h
    | paid who b =>
      cases who with
      | agent => exact h
      | expert => exact ⟨hx.1,h⟩
  have hy := hm (ev :: tail) h' (by simpa using k)
  cases ev with
  | submitted b => exact hy
  | paid who b =>
    cases who with
    | agent => exact hy
    | expert => exact hy.2

theorem mean_zero_of_expert_disagreement (P : Rules ι β T A E) (a : A) (tx ty : T)
    (ex ey : E) (truth : ℕ → β) (j n : ℕ) (H : History β) (priv : List (ι × Bool))
    (x D : ι → Bool) (keep : History β → Prop) (hH : completed H ≤ j)
    (hm : P.Matches tx ty ex ey keep H) (hne : P.expertBit tx ex H ≠ P.expertBit ty ey H)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    (P.actualTrace a tx ex truth j n (H ++ [.paid .expert (P.expertBit tx ex H)]) priv).mean
      p x (retained D keep (truth j)) ≤ 0 := by
  let H₁ := H ++ [PublicEvent.paid .expert (P.expertBit tx ex H)]
  let tree := P.actualTrace a tx ex truth j n H₁ priv
  apply QueryTree.mean_le hp hp'
  intro r
  change retained D keep (truth j) (tree.answer r) ≤ 0
  cases he : tree.answer r with
  | none => exact le_rfl
  | some v =>
    cases v with
    | pending => exact le_rfl
    | chosen v H' obs =>
      have hh : completed H₁ ≤ j := by rw [show H₁ = _ from rfl, completed_paid]; exact hH
      obtain ⟨tail,heq,_,hc⟩ := P.actualTrace_record_compatible a tx ex truth j n H₁ priv hh r v H' obs he
      have hk : ¬ keep H' := by
        intro hk
        have hy := hm (.paid .expert (P.expertBit tx ex H) :: tail) ⟨rfl,hc⟩
          (by simpa [heq,H₁] using hk)
        exact hne hy.1.symm
      simp [retained,hk]

/-- The likelihood payment for the next response is made only at a query
reachable before the current complete submission. -/
theorem one_query_transfer {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8)
    (x y D : ι → Bool) (i : ι) (priv : List (ι × Bool))
    (hd : x i ≠ y i → D i = true) (fx fy : Bool → ℝ) (hfy : ∀ b, 0 ≤ fy b)
    (h : ∀ b, fx b ≤ (1/7 : ℝ) ^ tally D (priv ++ [(i,b)]) * fy b) :
    ∑ b, responseMass (p i) (x i) b * fx b ≤
      (1/7 : ℝ) ^ tally D priv * ∑ b, responseMass (p i) (y i) b * fy b := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have hresp := response_tally_bound (hp i) (hp' i) (x i) (y i) b (D i) hd
  have hnon := responseMass_nonneg (p := p i) (by linarith [hp i]) (by linarith [hp' i]) (x i) b
  apply (mul_le_mul_of_nonneg_left (h b) hnon).trans
  rw [tally_snoc, pow_add]
  calc
    _ = (1/7 : ℝ) ^ tally D priv *
        (responseMass (p i) (x i) b * (1/7 : ℝ) ^ (if D i then 1 else 0 : ℕ) * fy b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hresp (hfy b)) (by positivity)

/-- Queries made before continuing from a fixed history are retained in every
subsequent chosen-answer trace. -/
theorem tally_mono_outputs (P : Rules ι β T A E) (a : A) (tx : T) (ex : E)
    (truth : ℕ → β) (j n : ℕ) (H : History β) (priv : List (ι × Bool)) (D : ι → Bool) :
    (P.actualTrace a tx ex truth j n H priv).AllOutputs (fun v => match v with
      | .pending => True
      | .chosen _ _ obs => tally D priv ≤ tally D obs) := by
  induction n generalizing H priv with
  | zero =>
    intro v hv
    cases Option.some.inj hv
    trivial
  | succ n ih =>
    rw [actualTrace]
    split
    · intro v hv; contradiction
    cases ha : P.agent a H priv with
    | query i =>
      dsimp only
      split
      · intro b
        apply (ih H (priv ++ [(i,b)])).mono
        intro v hv
        cases v with
        | pending => trivial
        | chosen v H' obs =>
          exact le_trans (show tally D priv ≤ tally D (priv ++ [(i,b)]) by
            rw [tally_snoc]; omega) hv
      · intro v hv; contradiction
    | sendBit b | takeExpertBit =>
      dsimp only
      split
      · exact ih _ _
      · intro v hv; contradiction
    | submit b =>
      dsimp only
      split
      · intro v hv; cases Option.some.inj hv; exact le_rfl
      · split
        · exact ih _ _
        · intro v hv; contradiction
    | abandon => intro v hv; contradiction
    | stall => intro v hv; cases Option.some.inj hv; trivial

theorem mean_le_tally (P : Rules ι β T A E) (a : A) (tx : T) (ex : E)
    (truth : ℕ → β) (j n : ℕ) (H : History β) (priv : List (ι × Bool))
    (x D : ι → Bool) (keep : History β → Prop)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    (P.actualTrace a tx ex truth j n H priv).mean p x (retained D keep (truth j)) ≤
      (1/7 : ℝ) ^ tally D priv := by
  apply QueryTree.mean_le hp hp'
  intro r
  cases he : (P.actualTrace a tx ex truth j n H priv).answer r with
  | none => simp [retained]
  | some v =>
    have h := (P.tally_mono_outputs a tx ex truth j n H priv D).answer r v he
    cases v with
    | pending => simp [retained]
    | chosen v H' obs =>
      simp only [retained]
      split
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      · positivity

/-- A finite-stage change-of-world bound. The histories before j have equal
truth. The two original expert tapes can differ and one may abandon before
the other. Only the current differing observations are discounted. -/
theorem same_prefix_transfer (P : Rules ι β T A E) (a : A) (tx ty : T) (ex ey : E)
    (u v : ℕ → β) (j n : ℕ) (H : History β) (priv : List (ι × Bool))
    (x y D : ι → Bool) (keep : History β → Prop)
    (hprev : ∀ k, k < j → u k = v k) (hdiff : u j ≠ v j)
    (hc : P.Covers j x y D) (hH : completed H ≤ j)
    (hm : P.Matches tx ty ex ey keep H)
    {p : ι → ℝ} (hp : ∀ i, 1/8 ≤ p i) (hp' : ∀ i, p i ≤ 3/8) :
    (P.actualTrace a tx ex u j n H priv).mean p x (retained D keep (u j)) ≤
      (1/7 : ℝ) ^ tally D priv * (P.actual a ty ey v j n H priv).mean p y (prefixLoss (v j)) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => by linarith [hp i]
  have hp1 : ∀ i, p i ≤ 1 := fun i => by linarith [hp' i]
  have hb (priv : List (ι × Bool)) (tree : QueryTree ι (PrefixAnswer β)) :
      0 ≤ (1/7 : ℝ) ^ tally D priv * tree.mean p y (prefixLoss (v j)) :=
    mul_nonneg (by positivity) (tree.mean_nonneg hp0 hp1 y _ (prefixLoss_nonneg _))
  induction n generalizing H priv with
  | zero => simp [actualTrace, actual, QueryTree.mean_terminal, retained, prefixLoss]
  | succ n ih =>
    by_cases hay : P.expertAbandons ty ey H = true
    · rw [actual, ite_eq_left hay, QueryTree.mean_terminal]
      change _ ≤ _ * (1 : ℝ)
      rw [mul_one]
      exact P.mean_le_tally a tx ex u j _ H priv x D keep hp0 hp1
    by_cases hax : P.expertAbandons tx ex H = true
    · rw [actualTrace, ite_eq_left hax, QueryTree.mean_terminal]
      exact hb _ _
    rw [actualTrace,actual,ite_eq_right hax,ite_eq_right hay]
    cases hd : P.agent a H priv with
    | query i =>
      dsimp only
      split
      · rename_i hall
        rw [QueryTree.mean_query, QueryTree.mean_query]
        apply one_query_transfer hp hp' x y D i priv (hc H i hH hall)
        · intro b
          exact QueryTree.mean_nonneg hp0 hp1 y _ _ (prefixLoss_nonneg _)
        · intro b
          exact ih H (priv ++ [(i,b)]) hH hm
      · rw [QueryTree.mean_terminal]; exact hb _ _
    | sendBit b =>
      dsimp only
      split
      · exact ih _ priv (by rw [completed_paid]; exact hH)
          (P.matches_next tx ty ex ey keep H hm (.paid .agent b) trivial)
      · rw [QueryTree.mean_terminal]; exact hb _ _
    | takeExpertBit =>
      dsimp only
      split
      · by_cases hs : P.expertBit tx ex H = P.expertBit ty ey H
        · rw [← hs]
          exact ih _ priv (by rw [completed_paid]; exact hH)
            (P.matches_next tx ty ex ey keep H hm (.paid .expert (P.expertBit tx ex H)) ⟨rfl,trivial⟩)
        · exact (P.mean_zero_of_expert_disagreement a tx ty ex ey u j n H priv x D keep hH hm
            hs hp0 hp1).trans (hb _ _)
      · rw [QueryTree.mean_terminal]; exact hb _ _
    | submit b =>
      dsimp only
      split
      · rw [QueryTree.mean_terminal, QueryTree.mean_terminal]
        simp only [retained]
        split
        · rename_i h
          rw [h.1, prefixLoss_wrong hdiff, mul_one]
        · exact mul_nonneg (by positivity) (prefixLoss_nonneg _ _)
      · rename_i hj
        rw [← hprev (completed H) (by omega)]
        split
        · exact ih _ priv (by rw [completed_submitted]; omega)
            (P.matches_next tx ty ex ey keep H hm (.submitted b) trivial)
        · rw [QueryTree.mean_terminal]; exact hb _ _
    | abandon | stall =>
      dsimp only
      rw [QueryTree.mean_terminal]
      exact hb _ _

end Rules
end
end PaperMath.Transcript.Protocol
