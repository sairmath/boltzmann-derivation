module

public import Boltzmann.HardSphere.ExtendedCollisionEventCorrespondence
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Almost-everywhere measurability of actual sorted E collision events

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Proposition 4.5(1), and its complete Appendix A proof, printed pages
27, 35 and 186--188.

The event reader is defined directly from the actual finite collision set
and its unique unordered physical pair, guarded by the original Alexander
exceptional set. Its definition does not use a collision word. Genuine
measurable word branches and the proved per-event correspondence supply
an almost-everywhere equal measurable representative at each fixed query
and rank. A collision at the query remains excluded by the strict-past
convention, so the zero query reads no event for any initial state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- The rank-th actual strict-past E collision, recording its sorted real
time and unique unordered physical pair. Exceptional initial states and
ranks beyond the actual finite history return none, without any certificate
or dynamical fallback on the exceptional set. -/
def extendedActualCollisionEvent
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) (initial : Configuration d N) :
    Option (ℝ × DistinctParticlePair N) :=
  if outside : initial ∉ input.exceptional then
    let certificate := input.extendedCertificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
    if inRange : rank < regular.strictPastCollisionCount then
      some (regular.strictPastCollisionEvent ⟨rank, inRange⟩)
    else none
  else none

/-- On an actual good input the event reader is exactly the sorted event
of the same selected trajectory, with its literal finite-horizon carrier. -/
theorem extendedActualCollisionEvent_of_not_mem
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) (initial : Configuration d N)
    (outside : initial ∉ input.exceptional)
    (regular : RegularTrajectoryOn epsilon
      (input.extendedCertificate initial outside).trajectory query) :
    input.extendedActualCollisionEvent query rank initial =
      if inRange : rank < regular.strictPastCollisionCount then
        some (regular.strictPastCollisionEvent ⟨rank, inRange⟩) else none := by
  simp only [extendedActualCollisionEvent, dite_eq_left outside]

/-- No trajectory is selected or evaluated on the original exceptional set. -/
theorem extendedActualCollisionEvent_of_mem
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) (initial : Configuration d N)
    (exceptional : initial ∈ input.exceptional) :
    input.extendedActualCollisionEvent query rank initial = none := by
  rw [extendedActualCollisionEvent, dite_eq_right (not_not.mpr exceptional)]

/-- Every rank is absent at the zero query, including exceptional states:
there is no strictly-past event at time zero. -/
@[simp]
theorem extendedActualCollisionEvent_zero
    (input : Proposition45AlexanderAERegularityInput reading context)
    (rank : ℕ) (initial : Configuration d N) :
    input.extendedActualCollisionEvent 0 rank initial = none := by
  by_cases outside : initial ∉ input.exceptional
  · let certificate := input.extendedCertificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory 0 :=
      ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside 0⟩
    have empty : regular.strictPastCollisionCount = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro time member
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ time from zero_le))
        ((regular.mem_strictPastCollisionTimeFinset).mp member).2
    rw [input.extendedActualCollisionEvent_of_not_mem 0 rank initial outside regular]
    simp [empty]
  · exact input.extendedActualCollisionEvent_of_mem 0 rank initial (not_not.mp outside)

/-- At fixed query and rank, the actual sorted event code has a measurable
representative assembled from disjoint genuine physical word branches.
Its identification with actual events uses the proved uniform per-event
rigidity, not a measurable choice of trajectory or collision word. -/
theorem aemeasurable_extendedActualCollisionEvent_of_lineLabeling
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0) (rank : ℕ) :
    AEMeasurable (input.extendedActualCollisionEvent query rank) volume := by
  obtain ⟨good, measurableGood, fullGood, outsideGood, partition⟩ :=
    input.exists_extendedAE_measurable_priorityBranchPartition hd he
  obtain ⟨reader, measurableReader, agrees, _outsideReader⟩ :=
    exists_measurable_definition73PriorityCollisionEvent
      he labels 0 (query : ℝ) good measurableGood rank
  have aeGood : ∀ᵐ initial : Configuration d M.lineCount ∂volume, initial ∈ good := by
    simpa only [Set.mem_compl_iff, not_not] using
      (measure_eq_zero_iff_ae_notMem.mp fullGood)
  apply measurableReader.aemeasurable.congr
  filter_upwards [aeGood,
    ae_bareExtended_allFiniteQueries_openGapWord_event_correspondence (M := M) hd he]
    with initial initialGood correspondence
  have outside : initial ∉ input.exceptional := outsideGood initialGood
  let certificate := input.extendedCertificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
  have memberUnion : initial ∈ ⋃ index : ℕ, (definition73PhysicalOpenGapPriorityBranch
      he labels 0 (query : ℝ) good index).source := by
    rw [(partition query labels).2.1]
    exact initialGood
  obtain ⟨index, member⟩ := Set.mem_iUnion.mp memberUnion
  have original := member
  rw [definition73PhysicalOpenGapPriorityBranch_source] at original
  have source := disjointed_subset
    (fun n => (definition73PhysicalOpenGapCollisionWordBranch
      he labels 0 (query : ℝ) (definition73CollisionWordNatEnumeration M n)).source)
    index original.2
  let word := definition73CollisionWordNatEnumeration M index
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  have gate : definition73ActualCollisionWordOpenGapGate he word
      0 (query : ℝ) (fun line => initial (labels line)) := by
    rw [definition73PhysicalOpenGapCollisionWordBranch_source] at source
    change definition73ActualCollisionWordOpenGapGate he word
      0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at source
    rwa [chart] at source
  obtain ⟨length, everyEvent⟩ := correspondence certificate query regular labels word gate
  rw [agrees index initial member]
  change definition73ActualCollisionWordEvent he labels word rank
    (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) = _
  rw [chart, input.extendedActualCollisionEvent_of_not_mem query rank initial outside regular]
  by_cases inRange : rank < regular.strictPastCollisionCount
  · rw [dite_eq_left inRange]
    exact everyEvent ⟨rank, inRange⟩
  · rw [dite_eq_right inRange]
    exact definition73ActualCollisionWordEvent_none_of_length_le
      he labels word rank (fun line => initial (labels line))
      (length ▸ le_of_not_gt inRange)

/-- Fixed-query, fixed-rank actual collision events are almost-everywhere
measurable for every finite original particle carrier, including empty and
one-particle carriers. The auxiliary empty incidence only provides a full
physical labeling; it does not define or choose the actual history. -/
theorem aemeasurable_extendedActualCollisionEvent
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) :
    AEMeasurable (input.extendedActualCollisionEvent query rank) volume := by
  let M : RawIncidence := physicalCollisionWordRawIncidence (N := N) []
  let labels : NormalizedLineLabeling M := Identity.equivFin
  exact input.aemeasurable_extendedActualCollisionEvent_of_lineLabeling
    (M := M) (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) context.dimension_at_least_two)
    context.epsilon_pos labels query rank

/-- The whole actual sorted strict-past event sequence at a fixed query is
AE measurable in the countable product space. Thus all event ranks share
one measurable representative at that query. -/
theorem aemeasurable_extendedActualCollisionEventSequence
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) :
    AEMeasurable (fun initial : Configuration d N =>
      fun rank : ℕ => input.extendedActualCollisionEvent query rank initial) volume :=
  AEMeasurable.of_eval (fun rank =>
    input.aemeasurable_extendedActualCollisionEvent query rank)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
