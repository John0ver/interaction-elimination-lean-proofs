module

public import PaperMath.Common.SensorMain
public import PaperMath.Common.ParityPolicy

/-! F.6 and N.1. A packet consists of the primitive observations for one query and one extra private flip. Its exact law gives the required virtual noise. -/
@[expose] public section
namespace PaperMath.Sensors.Coupling
noncomputable section
open scoped Classical
open LocalParity MeasureTheory FiniteProductLaw BSC
variable {ι : Type*} {s : ℕ}

variable (t : Tool ι s) (p : ι → ℝ)

local instance supportDec (q : Tool ι s) : DecidableEq q.support :=
  fun i j => Classical.propDecidable (i = j)

abbrev Packet := (t.support → Fin (trials s) → Bool) × Bool
abbrev rates := fun i : t.support => p i.val
def drift := extra (error s (rates t p)) t.noise
def packetWeight (z : Packet t) : ℝ :=
  flips (rates t p) (trials s) z.1 * matchingWeight (drift t p) z.2

/-- The virtual error is a function only of primitive flips and a
world-independent coin, on the same sample for every truth. -/
def virtual (z : Packet t) := LocalParity.read (answer z.1 z.2)

def reply (x : ι → ZMod 2) (z : Packet t) :=
  LocalParity.read (answer (observationArrayEquiv
    (fun i : t.support => LocalParity.read (x i.val)) (trials s) z.1) z.2)

theorem reply_eq (x : ι → ZMod 2) (z : Packet t) :
    reply t x z = Bool.xor (t.trueBit x) (virtual t z) := by
  have hi : Function.Injective LocalParity.bit :=
    Function.LeftInverse.injective (fun b => LocalParity.read_bit b)
  apply hi
  simp only [reply,virtual,bit_xor,bit_read,answer,Tool.trueBit]
  rw [LocalParity.xor (show Odd (trials s) from BoundedBlock.repetitions_odd _)]
  simp only [parity,bit_read,add_assoc]

theorem packet_sum : ∑ z, packetWeight t p z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [packetWeight,← Finset.mul_sum,show (∑ b, matchingWeight (drift t p) b) = 1
    from by simp [matchingWeight],mul_one,flips_sum]

variable (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8)
include hs hp

theorem packet_nonneg (z : Packet t) : 0 ≤ packetWeight t p z := by
  have h0 : ∀ i, 0 ≤ rates t p i := fun i => by unfold rates; linarith [(hp i.val).1]
  have hu : ∀ i, rates t p i ≤ 3/8 := fun i => (hp i.val).2
  have hd := extra_spec (small_error hs t.card _ h0 hu) t.window
  exact mul_nonneg (flips_nonneg h0 (fun i => by linarith [hu i]) z.1)
    ((response_weights hd.1 hd.2.1).1 z.2)

theorem packet_test (g : Bool → ℝ) :
    (∑ z, packetWeight t p z * g (virtual t z)) = ∑ b, matchingWeight t.noise b * g b := by
  have hx : t.trueBit 0 = false := by simp [Tool.trueBit,LocalParity.read]
  have hh (z : Packet t) : reply t 0 z = virtual t z := by rw [reply_eq,hx]; simp
  calc
    _ = t.imitate p 0 g := by
      simp_rw [← hh]
      rw [Fintype.sum_prod_type]
      simp only [packetWeight,Tool.imitate,simulated,Finset.mul_sum,mul_assoc]
      rfl
    _ = _ := by
      rw [t.exact_tool hs hp,hx]
      simp [Transcript.responseMass,matchingWeight]

def packetLaw (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) : Measure (Packet t) :=
  atomMeasure (packetWeight t p) (packet_nonneg t p hs hp) (packet_sum t p)

instance packetProbability (hs : 1 ≤ s) (hp : ∀ i, 1/8 ≤ p i ∧ p i ≤ 3/8) : IsProbabilityMeasure (packetLaw t p hs hp) := by
  unfold packetLaw; infer_instance

theorem packet_atom (b : Bool) :
    (Measure.map (virtual t) (packetLaw t p hs hp)) {b} = ENNReal.ofReal (matchingWeight t.noise b) := by
  have hf : Measurable (virtual t) := measurable_of_finite _
  have he : (Measure.map (virtual t) (packetLaw t p hs hp)).real {b} = matchingWeight t.noise b := by
    rw [← integral_indicator_one (measurableSet_singleton b),integral_map hf.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    rw [packetLaw,integral_atomMeasure,packet_test t p hs hp (({b} : Set Bool).indicator 1)]
    simp [Set.indicator]
  rw [← he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end
end PaperMath.Sensors.Coupling
