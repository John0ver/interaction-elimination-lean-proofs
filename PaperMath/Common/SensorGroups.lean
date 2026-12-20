module

public import PaperMath.Common.SensorCase

/-! B.6 for local tests. Earlier blocks determine all answers available before entry. The expert may use its full record and abandon privately. -/
@[expose] public section
namespace PaperMath.Sensors
noncomputable section
open scoped Classical
open Observation
variable {ι ρ κ I A E : Type*} [Fintype ι] [Fintype I] {m : ℕ}

section
open Transcript.Protocol
namespace Experiment
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)

abbrev Public (ι : Type*) := History (BlockAnswer ι)

def earlier (j : Fin m) (x : ι → ZMod 2) : ι → ZMod 2 :=
  fun i => if (X.stage i).val < j.val then x i else 0

theorem earlier_eq (j : Fin m) (x y : ι → ZMod 2) (h : X.earlier j x = X.earlier j y)
    (i : ι) (hi : (X.stage i).val < j.val) : x i = y i := by
  simpa only [earlier,hi,ite_true] using congrFun h i

def peers (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) : Finset (ι → ZMod 2) :=
  Finset.univ.filter (fun y => X.earlier j y = v ∧ X.P.Compatible (X.M.mulVec y) e [] H)

theorem mem_peers (e : E) (j : Fin m) (v y : ι → ZMod 2) (H : Public ι) :
    y ∈ X.peers e j v H ↔ X.earlier j y = v ∧ X.P.Compatible (X.M.mulVec y) e [] H := by
  simp [peers]

theorem peers_start (e : E) (j : Fin m) (v : ι → ZMod 2) :
    X.peers e j v [] = Finset.univ.filter (fun y => X.earlier j y = v) := by
  ext y
  simp [peers,Rules.Compatible]

theorem peers_agent (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (b : Bool) :
    X.peers e j v (H ++ [.paid .agent b]) = X.peers e j v H := by
  ext y
  simp [mem_peers,Rules.compatible_append,Rules.Compatible]

theorem peers_submit (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (a : BlockAnswer ι) :
    X.peers e j v (H ++ [.submitted a]) = X.peers e j v H := by
  ext y
  simp [mem_peers,Rules.compatible_append,Rules.Compatible]

theorem peers_expert (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (b : Bool) :
    X.peers e j v (H ++ [.paid .expert b]) = (X.peers e j v H).filter
      (fun y => X.P.expertBit (X.M.mulVec y) e H = b) := by
  ext y
  simp [mem_peers,Rules.compatible_append,Rules.Compatible,and_assoc]

/-- A block answer is charged as a minority if it has at most half of
the compatible inputs. Ties are charged on both sides. -/
def minority (e : E) (j : Fin m) (v : ι → ZMod 2) (H : Public ι) (b : BlockAnswer ι) : Prop :=
  (X.peers e j v H).card ≤ 2 * ((X.peers e j v H).filter
    (fun y => b ≠ X.answer y j.val)).card

/-- The public history just before a submission has no bit since the last
marker precisely when it has no proper prefix with the same marker count. -/
def opening {β : Type*} (j : ℕ) (H : History β) : Prop :=
  completed H = j ∧ ∀ L, L <+: H → completed L = j → L = H

def test (e : E) (j : Fin m) (x : ι → ZMod 2) (H : Public ι) : Prop :=
  opening j.val H ∧ X.minority e j (X.earlier j x) H (X.answer x j.val)

def blockMask (j : Fin m) (i : I) : Bool := decide ((X.slot i).val = j.val)

theorem blockMask_covers (j : Fin m) (x y : ι → ZMod 2) (he : X.earlier j x = X.earlier j y) :
    X.P.Covers j.val (X.data x) (X.data y) (X.blockMask j) := by
  intro H i hH hi hne
  have hs : (X.slot i).val = completed H := X.localQueries H i hi
  have ht : (X.slot i).val = j.val := by
    by_contra h
    exact hne (X.key_prev (X.earlier_eq j x y he) i (by omega))
  exact decide_eq_true ht

theorem blockMask_ends (j : Fin m) : X.P.EndsAt j.val (X.blockMask j) := by
  intro H i hH hi
  have hs : (X.slot i).val = completed H := X.localQueries H i hi
  exact decide_eq_false (by omega : ¬(X.slot i).val = j.val)

end Experiment
end

section
open Transcript.Protocol
namespace Experiment
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ) (H : Public ι) (o : List (I × Bool))

def weightedFree (x : ι → ZMod 2) : ℝ :=
  (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p (X.data x)
    (Transcript.Protocol.retained (X.blockMask j) (X.test e j x) (X.answer x j.val))

def prefixError (x : ι → ZMod 2) : ℝ :=
  (X.P.actual a (X.M.mulVec x) e (X.answer x) j.val k H o).mean X.p (X.data x)
    (prefixLoss (X.answer x j.val))

def difference (x : ι → ZMod 2) : ℝ :=
  X.weightedFree a e j k H o x - 2 * X.prefixError a e j k H o x

theorem weightedFree_nonneg (x : ι → ZMod 2) : 0 ≤ X.weightedFree a e j k H o x :=
  Transcript.QueryTree.mean_nonneg X.nonnegative X.le_one _ _ _ (fun b => (retained_bounds _ _ _ b).1)

theorem error_nonneg (x : ι → ZMod 2) : 0 ≤ X.prefixError a e j k H o x :=
  Transcript.QueryTree.mean_nonneg X.nonnegative X.le_one _ _ _ (prefixLoss_nonneg _)

theorem error_le_one (x : ι → ZMod 2) : X.prefixError a e j k H o x ≤ 1 :=
  Transcript.QueryTree.mean_le X.nonnegative X.le_one _ _ _ _ (fun _ => prefixLoss_le_one _ _)

theorem difference_ge (x : ι → ZMod 2) : -2 ≤ X.difference a e j k H o x := by
  unfold difference
  linarith [X.weightedFree_nonneg a e j k H o x, X.error_le_one a e j k H o x]

theorem free_only_at_entry (x : ι → ZMod 2) (hH : completed H = j.val)
    (h : 0 < X.weightedFree a e j k H o x) : X.test e j x H := by
  by_contra hn
  apply h.not_ge
  apply Transcript.QueryTree.mean_le X.nonnegative X.le_one
  intro r
  let tree := X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o
  change Transcript.Protocol.retained _ _ _ (tree.answer r) ≤ 0
  cases ht : tree.answer r with
  | none => exact le_rfl
  | some v =>
    cases v with
    | pending => exact le_rfl
    | chosen v H' obs =>
      obtain ⟨tail,he,_,_⟩ := X.P.actualTrace_record_compatible a (X.M.mulVec x) e
        (X.answer x) j.val k H o hH.le r v H' obs ht
      have hn' : ¬ X.test e j x H' := by
        intro hs
        exact hn ((hs.1.2 H ⟨tail,he.symm⟩ hH).symm ▸ hs)
      simp [Transcript.Protocol.retained,hn']

/-- On this event the expert has no current-stage bit to match. Survival
can differ in the two worlds. -/
theorem free_transfer (x y : ι → ZMod 2) (hH : completed H = j.val)
    (he : X.earlier j x = X.earlier j y) (hne : X.answer x j.val ≠ X.answer y j.val) :
    X.weightedFree a e j k H o x ≤ X.prefixError a e j k H o y := by
  have hm : X.P.Matches (X.M.mulVec x) (X.M.mulVec y) e e (X.test e j x) H := by
    intro tail _ ht
    have ht' := ht.1.2 H ⟨tail,rfl⟩ hH
    have hnil : tail = [] := by
      have hlen := congrArg List.length ht'
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hnil]
    trivial
  have h := X.P.same_prefix_transfer a (X.M.mulVec x) (X.M.mulVec y) e e
    (X.answer x) (X.answer y) j.val k H o (X.data x) (X.data y)
    (X.blockMask j) (X.test e j x) (earlier_answers X.stage X.u x y _ (X.earlier_eq j x y he))
    hne (X.blockMask_covers j x y he) hH.le hm X.low X.high
  exact h.trans (mul_le_of_le_one_left (X.error_nonneg a e j k H o y)
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem group_at_entry (v : ι → ZMod 2) (hH : completed H = j.val) :
    ∑ x ∈ X.peers e j v H, X.difference a e j k H o x ≤ 0 := by
  apply minority_average _ _ _ (X.error_nonneg a e j k H o)
  intro x hx hpos
  have hm := (X.free_only_at_entry a e j k H o x hH hpos).2
  have he := ((X.mem_peers e j v x H).mp hx).1
  rw [he] at hm
  refine ⟨_,Finset.filter_subset _ _,hm,?_⟩
  intro y hy
  obtain ⟨hy',hne⟩ := Finset.mem_filter.mp hy
  exact X.free_transfer a e j k H o x y hH (he.trans ((X.mem_peers e j v y H).mp hy').1.symm) hne

end Experiment
end

section
namespace Experiment
open Transcript Transcript.Protocol
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ) (H : Public ι) (o : List (I × Bool))

theorem aborted_value (x : ι → ZMod 2) (h : X.P.expertAbandons (X.M.mulVec x) e H = true) :
    X.difference a e j (k+1) H o x = -2 := by
  simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,
    QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_send (x : ι → ZMod 2) (b : Bool) (ha : X.P.agent a H o = .sendBit b) :
    X.difference a e j (k+1) H o x ≤ X.difference a e j k (H ++ [.paid .agent b]) o x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    exact X.difference_ge _ _ _ _ _ _ _
  by_cases hp : X.P.parser H = .agent
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      Bool.false_eq_true,ite_false,ite_true,le_refl]
  · apply le_trans _ (X.difference_ge _ _ _ _ _ _ _)
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_receive (x : ι → ZMod 2) (ha : X.P.agent a H o = .takeExpertBit) :
    X.difference a e j (k+1) H o x ≤
      X.difference a e j k (H ++ [.paid .expert (X.P.expertBit (X.M.mulVec x) e H)]) o x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    exact X.difference_ge _ _ _ _ _ _ _
  by_cases hp : X.P.parser H = .expert
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      Bool.false_eq_true,ite_false,ite_true,le_refl]
  · apply le_trans _ (X.difference_ge _ _ _ _ _ _ _)
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_submit (x : ι → ZMod 2) (b : BlockAnswer ι) (ha : X.P.agent a H o = .submit b)
    (hj : completed H < j.val) :
    X.difference a e j (k+1) H o x ≤ X.difference a e j k (H ++ [.submitted b]) o x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    exact X.difference_ge _ _ _ _ _ _ _
  by_cases hp : b = X.answer x (completed H)
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,hj.ne,
      Bool.false_eq_true,ite_false,ite_true,le_refl]
  · apply le_trans _ (X.difference_ge _ _ _ _ _ _ _)
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hp,hj.ne,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]

theorem difference_query (x : ι → ZMod 2) (i : I) (ha : X.P.agent a H o = .query i)
    (hi : X.P.allowed H i = true) :
    X.difference a e j (k+1) H o x ≤
      ∑ b, responseMass (X.p i) (X.data x i) b * X.difference a e j k H (o ++ [(i,b)]) x := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    calc
      _ = ∑ b, responseMass (X.p i) (X.data x i) b * (-2 : ℝ) := by
        rw [← Finset.sum_mul,responseMass_sum,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (X.difference_ge _ _ _ _ _ _ _)
          (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _)
  · simp only [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,h,ha,hi,
      Bool.false_eq_true,ite_false,ite_true,QueryTree.mean_query,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    exact le_of_eq (by congr 1; apply Finset.sum_congr rfl; intros; ring)

theorem difference_stopped (x : ι → ZMod 2)
    (ha : X.P.agent a H o = .abandon ∨ X.P.agent a H o = .stall ∨
      ∃ i, X.P.agent a H o = .query i ∧ X.P.allowed H i ≠ true) :
    X.difference a e j (k+1) H o x ≤ 0 := by
  by_cases h : X.P.expertAbandons (X.M.mulVec x) e H = true
  · rw [X.aborted_value a e j k H o x h]
    norm_num
  rcases ha with ha | ha | ⟨i,ha,hi⟩ <;>
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual, * ,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]
end Experiment
end

section
namespace Experiment
open Transcript Transcript.Protocol
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)
  (a : A) (e : E) (j : Fin m) (k : ℕ)

theorem group_bound (v : ι → ZMod 2) (H : Public ι) (o : List (I × Bool))
    (hH : completed H ≤ j.val) :
    ∑ x ∈ X.peers e j v H, X.difference a e j k H o x ≤ 0 := by
  induction k generalizing H o with
  | zero =>
    simp [difference,weightedFree,prefixError,Rules.actualTrace,Rules.actual,
      QueryTree.mean_terminal,Transcript.Protocol.retained,prefixLoss]
  | succ k ih =>
    rcases hH.eq_or_lt with he | hlt
    · exact X.group_at_entry a e j (k+1) H o v he
    cases ha : X.P.agent a H o with
    | abandon =>
      exact Finset.sum_nonpos (fun x _ => X.difference_stopped a e j k H o x (.inl ha))
    | stall =>
      exact Finset.sum_nonpos (fun x _ => X.difference_stopped a e j k H o x (.inr (.inl ha)))
    | submit b =>
      have h := ih (H ++ [.submitted b]) o (by rw [completed_submitted]; exact hlt)
      rw [X.peers_submit] at h
      exact (Finset.sum_le_sum fun x _ => X.difference_submit a e j k H o x b ha hlt).trans h
    | sendBit b =>
      have h := ih (H ++ [.paid .agent b]) o (by rw [completed_paid]; exact hlt.le)
      rw [X.peers_agent] at h
      exact (Finset.sum_le_sum fun x _ => X.difference_send a e j k H o x b ha).trans h
    | takeExpertBit =>
      let f := fun x => X.P.expertBit (X.M.mulVec x) e H
      rw [← Finset.sum_fiberwise (X.peers e j v H) f]
      apply Finset.sum_nonpos
      intro b _
      have h := ih (H ++ [.paid .expert b]) o (by rw [completed_paid]; exact hlt.le)
      rw [X.peers_expert] at h
      apply le_trans _ h
      apply Finset.sum_le_sum
      intro x hx
      have he : X.P.expertBit (X.M.mulVec x) e H = b := (Finset.mem_filter.mp hx).2
      exact he ▸ X.difference_receive a e j k H o x ha
    | query i =>
      by_cases hi : X.P.allowed H i = true
      · have hs : (X.slot i).val = completed H := X.localQueries H i hi
        calc
          _ ≤ ∑ x ∈ X.peers e j v H, ∑ b, responseMass (X.p i) (X.data v i) b *
              X.difference a e j k H (o ++ [(i,b)]) x := by
            apply Finset.sum_le_sum
            intro x hx
            have he : ∀ a, (X.stage a).val < j.val → x a = v a := by
              intro a ha
              have hh := congrFun ((X.mem_peers e j v x H).mp hx).1 a
              simpa only [earlier,ha,ite_true] using hh
            rw [← X.key_prev he i (hs.trans_lt hlt)]
            exact X.difference_query a e j k H o x i ha hi
          _ ≤ 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_nonpos
            intro b _
            rw [← Finset.mul_sum]
            exact mul_nonpos_of_nonneg_of_nonpos
              (responseMass_nonneg (X.nonnegative i) (X.le_one i) _ _) (ih _ _ hlt.le)
      · exact Finset.sum_nonpos fun x _ =>
          X.difference_stopped a e j k H o x (.inr (.inr ⟨i,ha,hi⟩))

theorem fixed_tape_comparison :
    (∑ x, X.weightedFree a e j k [] [] x) ≤ 2 * ∑ x, X.prefixError a e j k [] [] x := by
  have h : ∑ x, X.difference a e j k [] [] x ≤ 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (X.earlier j)]
    apply Finset.sum_nonpos
    intro v _
    rw [← X.peers_start e j v]
    exact X.group_bound a e j k v [] [] (by simp [completed])
  simpa only [difference,Finset.sum_sub_distrib,← Finset.mul_sum,sub_nonpos] using h
end Experiment
end

section
namespace Experiment
open Transcript Transcript.Protocol
variable {ι ρ A E : Type*} [Fintype ι] {I : Type*} [Fintype I] {m : ℕ}
  [MeasurableSpace A] [MeasurableSpace E] (X : Experiment ι ρ I A E m)
  (a : A) (e : E) (j : Fin m)

theorem initial_piece (k : ℕ) (H : Public ι) (o : List (I × Bool)) (hH : completed H ≤ j.val)
    (w : ℕ → I → Bool) (x : ι → ZMod 2) (L : Public ι) (u : List (I × Bool))
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k H o).evaluate
      (X.data x) w = some (.chosen (X.answer x j.val) L u)) :
    H <+: L := by
  obtain ⟨tail,he,_,_⟩ := (X.P.actualTrace_allOutputs a (X.M.mulVec x) e (X.answer x)
    j.val k H o hH).evaluate _ w _ hx
  exact ⟨tail,he.symm⟩

theorem recover_expert_bit (k : ℕ) (H : Public ι) (o : List (I × Bool)) (hH : completed H ≤ j.val)
    (w : ℕ → I → Bool) (x : ι → ZMod 2) (L : Public ι) (u : List (I × Bool))
    (T : List Bool) (ht : paidWord L <+: T)
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val k
      (H ++ [.paid .expert (X.P.expertBit (X.M.mulVec x) e H)]) o).evaluate
      (X.data x) w = some (.chosen (X.answer x j.val) L u)) :
    paidWord H ++ [X.P.expertBit (X.M.mulVec x) e H] <+: T := by
  have h := X.initial_piece a e j k _ o (by rw [completed_paid]; exact hH) w x L u hx
  have hh := (paid_prefix h).trans ht
  rw [paid_append] at hh
  exact hh

theorem common_free_history (x y : ι → ZMod 2)
    (he : ∀ i, (X.stage i).val < j.val → x i = y i)
    (L K : Public ι) (u v : List (I × Bool)) (T : List Bool)
    (hL : opening j.val L) (hK : opening j.val K)
    (hl : paidWord L <+: T) (hk : paidWord K <+: T)
    (n : ℕ) (H : Public ι) (o : List (I × Bool)) (hH : completed H ≤ j.val) (w : ℕ → I → Bool)
    (hx : (X.P.actualTrace a (X.M.mulVec x) e (X.answer x) j.val n H o).evaluate
      (X.data x) w = some (.chosen (X.answer x j.val) L u))
    (hy : (X.P.actualTrace a (X.M.mulVec y) e (X.answer y) j.val n H o).evaluate
      (X.data y) w = some (.chosen (X.answer y j.val) K v)) :
    L = K := by
  induction n generalizing H o w with
  | zero => simp [Rules.actualTrace,QueryTree.evaluate] at hx
  | succ n ih =>
    rcases hH.eq_or_lt with hj | hj
    · exact (hL.2 H (X.initial_piece a e j _ _ _ hj.le _ _ _ _ hx) hj).symm.trans
        (hK.2 H (X.initial_piece a e j _ _ _ hj.le _ _ _ _ hy) hj)
    rw [Rules.actualTrace] at hx hy
    split at hx
    · contradiction
    split at hy
    · contradiction
    cases hd : X.P.agent a H o with
    | query i =>
      simp only [hd] at hx hy
      by_cases hi : X.P.allowed H i = true
      · have hs : (X.slot i).val = completed H := X.localQueries H i hi
        have hbit := X.key_prev he i (hs.trans_lt hj)
        rw [ite_eq_left hi,QueryTree.evaluate,hbit] at hx
        rw [ite_eq_left hi,QueryTree.evaluate] at hy
        exact ih _ _ hj.le _ hx hy
      · simp [hi,QueryTree.evaluate] at hx
    | sendBit b =>
      simp only [hd] at hx hy
      split at hx
      · rename_i hp
        rw [ite_eq_left hp] at hy
        exact ih _ _ (by rw [completed_paid]; exact hj.le) _ hx hy
      · contradiction
    | takeExpertBit =>
      simp only [hd] at hx hy
      split at hx
      · rename_i hp
        rw [ite_eq_left hp] at hy
        have hbit := same_next_bit (X.recover_expert_bit a e j n H o hj.le w x L u T hl hx)
          (X.recover_expert_bit a e j n H o hj.le w y K v T hk hy)
        rw [hbit] at hx
        exact ih _ _ (by rw [completed_paid]; exact hj.le) _ hx hy
      · contradiction
    | submit b =>
      simp only [hd,ite_eq_right hj.ne] at hx hy
      split at hx
      · split at hy
        · exact ih _ _ (by rw [completed_submitted]; exact hj) _ hx hy
        · contradiction
      · contradiction
    | abandon | stall => simp [hd,QueryTree.evaluate] at hx
end Experiment
end

end
end PaperMath.Sensors
