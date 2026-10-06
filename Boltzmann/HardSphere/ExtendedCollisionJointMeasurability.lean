module

public import Boltzmann.HardSphere.ExtendedCollisionJointHistory
public import Boltzmann.HardSphere.ExtendedCollisionJointReconstruction
public import Boltzmann.HardSphere.ExtendedCollisionJointEndpoint

/-!
# Joint AE measurability of actual E collision histories

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Proposition 4.5(1), and the complete Appendix A proof, printed pages
27, 35 and 186--188. Observation time and the original initial
configuration carry the literal product measure `volume.prod volume`.

The actual history at every query is proved to be the exact time truncation
of each larger integer history. Countably many measurable integer-history
representatives therefore give a jointly measurable representative agreeing
for all queries off one initial null set. Every rank retains its actual
sorted time and original unordered physical pair. First-absent decoding
then gives the actual strict-past count. No measurable word choice is an
input. These are strict-past histories, including the empty history at zero;
closed-count endpoints are treated separately by product-nullity and Fubini.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- A single jointly measurable representative of the actual sorted event
sequence agrees for every query outside one initial null set. This stronger
representative statement does not exclude actual collisions at all times. -/
theorem exists_measurable_joint_extendedActualCollisionEventSequence
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∃ reader : ℝ≥0 × Configuration d N → ℕ → Option (ℝ × DistinctParticlePair N),
      Measurable reader ∧ ∀ᵐ initial : Configuration d N ∂volume,
        ∀ query : ℝ≥0, reader (query, initial) =
          fun rank => input.extendedActualCollisionEvent query rank initial := by
  let history := fun (query : ℝ≥0) (initial : Configuration d N) (rank : ℕ) =>
    input.extendedActualCollisionEvent query rank initial
  let truncate := fun (query : ℝ≥0)
      (events : ℕ → Option (ℝ × DistinctParticlePair N)) (rank : ℕ) =>
    collisionEventBefore query (events rank)
  apply exists_measurable_joint_of_integer_reconstruction volume history truncate
  · apply measurable_pi_lambda
    intro rank
    exact (measurable_collisionEventBefore N).comp
      (measurable_fst.prodMk ((measurable_pi_apply rank).comp measurable_snd))
  · intro horizon
    exact input.aemeasurable_extendedActualCollisionEventSequence horizon
  · intro query horizon below initial
    funext rank
    exact input.extendedActualCollisionEvent_truncate below.le rank initial

/-- The entire actual strict-past event sequence is AE measurable jointly
in query time and initial configuration for the product volume measure. -/
theorem aemeasurable_joint_extendedActualCollisionEventSequence
    (input : Proposition45AlexanderAERegularityInput reading context) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      fun rank : ℕ => input.extendedActualCollisionEvent p.1 rank p.2)
      (volume.prod volume) := by
  obtain ⟨reader, measurableReader, agrees⟩ :=
    input.exists_measurable_joint_extendedActualCollisionEventSequence
  apply measurableReader.aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae agrees] with p same
  exact same p.1

/-- Each actual event jointly records its sorted real time and its original
unordered physical particle pair, with none at exhausted ranks. -/
theorem aemeasurable_joint_extendedActualCollisionEvent
    (input : Proposition45AlexanderAERegularityInput reading context) (rank : ℕ) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      input.extendedActualCollisionEvent p.1 rank p.2) (volume.prod volume) :=
  input.aemeasurable_joint_extendedActualCollisionEventSequence.eval rank

/-- The actual sorted event time as a real value, with a separate absent
point rather than an arbitrary physical time when the event is missing. -/
def extendedActualCollisionTimeCode
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) (initial : Configuration d N) : ℝ ⊕ PUnit :=
  collisionEventTimeCode (input.extendedActualCollisionEvent query rank initial)

/-- The actual unordered original-particle pair, with a separate absent
point when the event rank is exhausted or the initial state is exceptional. -/
def extendedActualCollisionPairCode
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) (initial : Configuration d N) :
    DistinctParticlePair N ⊕ PUnit :=
  collisionEventPairCode (input.extendedActualCollisionEvent query rank initial)

/-- The real time of the rank-th actual sorted event is jointly AE measurable. -/
theorem aemeasurable_joint_extendedActualCollisionTimeCode
    (input : Proposition45AlexanderAERegularityInput reading context) (rank : ℕ) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      input.extendedActualCollisionTimeCode p.1 rank p.2) (volume.prod volume) :=
  (measurable_collisionEventTimeCode N).comp_aemeasurable
    (input.aemeasurable_joint_extendedActualCollisionEvent rank)

/-- The original unordered physical pair of the rank-th event is jointly
AE measurable, with no molecular labels or oriented pair choices retained. -/
theorem aemeasurable_joint_extendedActualCollisionPairCode
    (input : Proposition45AlexanderAERegularityInput reading context) (rank : ℕ) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      input.extendedActualCollisionPairCode p.1 rank p.2) (volume.prod volume) :=
  (measurable_collisionEventPairCode N).comp_aemeasurable
    (input.aemeasurable_joint_extendedActualCollisionEvent rank)

/-- All actual sorted event times form a jointly AE measurable sequence. -/
theorem aemeasurable_joint_extendedActualCollisionTimeSequence
    (input : Proposition45AlexanderAERegularityInput reading context) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      fun rank : ℕ => input.extendedActualCollisionTimeCode p.1 rank p.2)
      (volume.prod volume) :=
  aemeasurable_pi_lambda _ (fun rank =>
    input.aemeasurable_joint_extendedActualCollisionTimeCode rank)

/-- All actual original unordered pairs form a jointly AE measurable sequence. -/
theorem aemeasurable_joint_extendedActualCollisionPairSequence
    (input : Proposition45AlexanderAERegularityInput reading context) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      fun rank : ℕ => input.extendedActualCollisionPairCode p.1 rank p.2)
      (volume.prod volume) :=
  aemeasurable_pi_lambda _ (fun rank =>
    input.aemeasurable_joint_extendedActualCollisionPairCode rank)

/-- The actual strict-past collision count is jointly AE measurable. It is
recovered from the proved actual event sequence by its first absent rank. -/
theorem aemeasurable_joint_extendedStrictPastCollisionCount
    (input : Proposition45AlexanderAERegularityInput reading context) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      input.extendedStrictPastCollisionCount p.1 p.2) (volume.prod volume) := by
  have decoded := (measurable_collisionEventSequenceLength N).comp_aemeasurable
    input.aemeasurable_joint_extendedActualCollisionEventSequence
  apply decoded.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (measure_eq_zero_iff_ae_notMem.mp input.exceptional_null)] with p outside
  exact collisionEventSequenceLength_eq _ _ (fun rank =>
    input.extendedActualCollisionEvent_eq_none_iff p.1 rank p.2 outside)

/-- The actual closed-interval count is jointly AE measurable. Endpoint
collisions are removed only by the independently proved product-null set. -/
theorem aemeasurable_joint_extendedClosedCollisionCount
    (input : Proposition45AlexanderAERegularityInput reading context) :
    AEMeasurable (fun p : ℝ≥0 × Configuration d N =>
      input.extendedClosedCollisionCount p.1 p.2) (volume.prod volume) :=
  input.aemeasurable_joint_extendedStrictPastCollisionCount.congr
    input.ae_prod_extendedClosedCollisionCount_eq_strictPast.symm

/-- The time-zero fiber is retained explicitly, independently of the fact
that a single observation time has zero time volume. Strict histories are
empty pointwise; the closed count vanishes by fixed-time collision nullity. -/
theorem ae_extendedCollisionJoint_zero
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      input.extendedStrictPastCollisionCount 0 initial = 0 ∧
      input.extendedClosedCollisionCount 0 initial = 0 ∧
      ∀ rank : ℕ, input.extendedActualCollisionEvent 0 rank initial = none := by
  filter_upwards [input.ae_extendedClosedCollisionCount_zero] with initial closedZero
  exact ⟨input.extendedStrictPastCollisionCount_zero initial, closedZero,
    fun rank => input.extendedActualCollisionEvent_zero rank initial⟩

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
