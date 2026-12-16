module

public import Boltzmann.HardSphere.ExtendedCollisionEventMeasurableBranch
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Measurability of actual E collision counts at a fixed query

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Proposition 4.5(1), and its complete Appendix A proof, printed pages
27, 35 and 186--188. Counts refer to actual velocity-jump collision times
of the selected E trajectory, not a chosen word. Priority cells give a
measurable representative; the proved finite-history length rigidity
identifies it with the actual strict-past count almost everywhere.
Fixed-time collision nullity then handles the closed interval, including
query zero. No measurable collision-word choice is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- The number of actual collisions strictly before the query. The raw
identity fallback is used only on the supplied exceptional null set. -/
def extendedStrictPastCollisionCount
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (initial : Configuration d N) : ℕ :=
  (collisionTimesUpTo epsilon
    (fun time => input.extendedAERealization.flowMap time initial) query ∩ Iio query).ncard

/-- Actual collision count on the closed interval from zero through query. -/
def extendedClosedCollisionCount
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (initial : Configuration d N) : ℕ :=
  (collisionTimesUpTo epsilon
    (fun time => input.extendedAERealization.flowMap time initial) query).ncard

/-- At each fixed observation time, the actual strict-past collision count
is AE measurable. A measurable disjoint partition constructs the readout;
word selection measurability is not an input. -/
theorem aemeasurable_extendedStrictPastCollisionCount
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    AEMeasurable (input.extendedStrictPastCollisionCount query) volume := by
  let M := physicalCollisionWordRawIncidence (N := N) []
  let labels : NormalizedLineLabeling M := Identity.equivFin
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < (2 : ℕ))
    context.dimension_at_least_two
  let he := context.epsilon_pos
  obtain ⟨good, hgood, goodFull, goodSubset, partition⟩ :=
    input.exists_extendedAE_measurable_priorityBranchPartition (M := M) hd he
  let cells := fun index => (definition73PhysicalOpenGapPriorityBranch
    he labels 0 (query : ℝ) good index).source
  obtain ⟨readout, measurableReadout, onCell, _outside⟩ :=
    exists_measurable_of_disjoint_cells cells
      (fun index => ((partition query labels).2.2 index).2.2.1)
      (partition query labels).1
      (fun index _ => (definition73CollisionWordNatEnumeration M index).length)
      (fun _ => measurable_const) 0
  apply measurableReadout.aemeasurable.congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp goodFull,
    ae_bareExtended_allFiniteQueries_openGapWord_length_and_output (M := M) hd he]
    with initial inGood rigidity
  have initialGood : initial ∈ good := not_not.mp inGood
  have outside : initial ∉ input.exceptional := goodSubset initialGood
  let certificate := input.extendedCertificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible,
      input.extended_finiteCollisions_off_exceptional initial outside query⟩
  have covered : initial ∈ ⋃ index, cells index := by
    rw [(partition query labels).2.1]
    exact initialGood
  obtain ⟨index, inCell⟩ := Set.mem_iUnion.mp covered
  have originalSource := inCell
  change initial ∈ (definition73PhysicalOpenGapPriorityBranch
    he labels 0 (query : ℝ) good index).source at originalSource
  rw [definition73PhysicalOpenGapPriorityBranch_source] at originalSource
  have wordSource := disjointed_subset
    (fun n => (definition73PhysicalOpenGapCollisionWordBranch he labels 0 (query : ℝ)
      (definition73CollisionWordNatEnumeration M n)).source) index originalSource.2
  rw [definition73PhysicalOpenGapCollisionWordBranch_source] at wordSource
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  change definition73ActualCollisionWordOpenGapGate he
    (definition73CollisionWordNatEnumeration M index) 0 (query : ℝ)
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at wordSource
  rw [chart] at wordSource
  have length := (rigidity certificate query regular labels
    (definition73CollisionWordNatEnumeration M index) wordSource).1
  have actualTrajectory : (fun time => input.extendedAERealization.flowMap time initial) =
      certificate.trajectory := by
    funext time
    exact input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  rw [onCell index inCell]
  change _ = (collisionTimesUpTo epsilon
    (fun time => input.extendedAERealization.flowMap time initial) query ∩ Iio query).ncard
  rw [actualTrajectory]
  exact length.trans regular.strictPastCollisionCount_eq_ncard

/-- Fixed-time collision nullity identifies closed and strict-past actual
counts almost everywhere. This also applies at query zero. -/
theorem ae_extendedClosedCollisionCount_eq_strictPast
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    input.extendedClosedCollisionCount query =ᵐ[volume]
      input.extendedStrictPastCollisionCount query := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp (input.extended_fixedTimeCollision_null query)]
    with initial outside noCollision
  have actualTrajectory : (fun time => input.extendedAERealization.flowMap time initial) =
      (input.extendedCertificate initial outside).trajectory := by
    funext time
    exact input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  have atQuery : ¬ CollisionAt epsilon
      (fun time => input.extendedAERealization.flowMap time initial) query := by
    rw [actualTrajectory]
    intro collision
    exact noCollision ⟨outside, collision⟩
  apply congrArg Set.ncard
  ext time
  constructor
  · intro ht
    refine ⟨ht, ?_⟩
    change time < query
    apply lt_of_le_of_ne ht.2
    intro equal
    obtain rfl := NNReal.coe_injective equal
    exact atQuery ht.1
  · exact fun ht => ht.1

/-- The actual closed-interval count is AE measurable at every fixed query,
using the supplied fixed-time collision nullity rather than an endpoint word. -/
theorem aemeasurable_extendedClosedCollisionCount
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    AEMeasurable (input.extendedClosedCollisionCount query) volume :=
  (input.aemeasurable_extendedStrictPastCollisionCount query).congr
    (input.ae_extendedClosedCollisionCount_eq_strictPast query).symm

/-- There are no strictly past nonnegative collision times at query zero. -/
@[simp]
theorem extendedStrictPastCollisionCount_zero
    (input : Proposition45AlexanderAERegularityInput reading context)
    (initial : Configuration d N) : input.extendedStrictPastCollisionCount 0 initial = 0 := by
  have empty : collisionTimesUpTo epsilon
      (fun time => input.extendedAERealization.flowMap time initial) 0 ∩ Iio 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro time ht
    exact not_lt_of_ge (bot_le : (0 : ℝ≥0) ≤ time) ht.2
  simp only [extendedStrictPastCollisionCount, empty, Set.ncard_empty]

/-- In particular, the actual closed count at time zero vanishes AE. -/
theorem ae_extendedClosedCollisionCount_zero
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume, input.extendedClosedCollisionCount 0 initial = 0 := by
  filter_upwards [input.ae_extendedClosedCollisionCount_eq_strictPast 0] with initial equal
  exact equal.trans (input.extendedStrictPastCollisionCount_zero initial)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
