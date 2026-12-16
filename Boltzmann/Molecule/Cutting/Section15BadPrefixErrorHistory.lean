module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixErrorPartition
public import Boltzmann.Molecule.Cutting.Section15BadPrefixActual
public import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph

/-!
# From the genuine Definition 4.6 error set to a bad actual history

Source: Definition 4.6, equations (4.5)--(4.6), and the first-bad-prefix
selection used in Section 15. The existing semantically certified context
supplies a genuine reduction witness of its selected view. No equality
between that oracle-selected molecule and a canonical candidate is used.
Instead its actual event graph is compared with the same E history's
original strict collision word, fixing every physical particle and clock.

The pointwise noncontact condition at the fixed ORIGINAL endpoint rules
out a terminal event of every extension of this history. It is stronger
than merely excluding an event of one extension, and is kept explicit.
No AE exclusion is evaluated at an input-dependent time. The context's
semantic reduction soundness remains supplied upstream; it is not
constructed here. No first-band or layer-index convention is changed.

In particular, the existing ConcreteHistoryOracleFirstBandObstruction
proves that this global semantic-oracle premise is uninhabited for two
particles in the paper parameter regime. The context client below is
therefore a conditional adapter, NOT a construction of a genuine global
Definition 4.6 context or an unconditional source theorem. The local
single-history witness results do not assume that global oracle. None of
the proofs uses the obstruction to eliminate False.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

/-- Actual word caps transfer to any genuinely witnessed reduction of the
same closed history when its extension's terminal event is excluded.
This compares exact local component carriers, not global ranks or sizes. -/
theorem section15HistoryWitness_component_bounds_of_word_caps
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (history : AdmissibleHistory d N epsilon query)
    (historyEq : history.1 = restrictTrajectory gamma query)
    (view : Definition43CMoleculePrefixView N)
    (witness : Definition43HistoryReductionWitness (tau := tau) history view)
    (noTerminal : ∀ extension : RawTrajectory d N,
      restrictTrajectory extension query = history.1 → ¬ CollisionAt epsilon extension query)
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda)
    (caps : (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma) :
    ∀ component, view.componentParticleLineNumber component ≤ Lambda ∧
      view.componentRecollisionNumber component ≤ (Gamma : ℤ) := by
  cases witness with
  | zeroLayer extension admissible equal reduction =>
      intro component
      exact ⟨lambdaPositive, by simp⟩
  | positiveLayers positive extension admissible equal reduction labels =>
      letI := reduction.collisionEventFintype
      let sourceStrict : Fintype {event : CollisionOccurrenceOn epsilon extension query //
        event.time < query} := inferInstance
      let actualStrict := regular.strictPastCollisionOccurrenceFintype
      let same : TrajectoryPrefixEquivalent query extension gamma := equal.trans historyEq
      let comparison :=
        (closedCollisionEventGraphIsoStrict_of_not_terminalCollision
          (noTerminal extension equal) reduction.collisionEventFintype sourceStrict).trans
        ((same.strictCollisionEventGraphIso epsilon sourceStrict actualStrict).trans
          regular.strictPastCollisionEventGraphIso)
      let sourceGraph := @closedCollisionEventGraph d N epsilon extension query
        reduction.collisionEventFintype
      let targetGraph := orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs
      have fixed (particle : Fin N) :
          comparison.componentEquiv (sourceGraph.componentOf particle) =
            targetGraph.componentOf particle := by
        rw [comparison.componentEquiv_componentOf]
        rfl
      intro component
      obtain ⟨particle, rfl⟩ := definition43ComponentOfParticle_surjective
        (.positiveLayers positive) component
      have cards := Fintype.card_congr
        (comparison.componentSubgraphVertexEquiv (sourceGraph.componentOf particle))
      have ranks := comparison.componentSubgraph_circuitRank_eq (sourceGraph.componentOf particle)
      rw [fixed particle] at cards ranks
      constructor
      · rw [definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
          positive reduction labels particle]
        exact cards.trans_le (caps particle).1
      · rw [definition43Positive_componentRecollisionNumber_eq_eventGraphRank
          positive reduction labels particle]
        exact ranks.trans_le (caps particle).2

/-- A single genuine history witness and failure of its ORIGINAL (4.5)
partition imply actual-word failure, without any global reduction oracle.
This local form remains available to a constructed endpoint witness. -/
theorem section15HistoryWitness_error_actual_word_bad
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (history : AdmissibleHistory d N epsilon query)
    (historyEq : history.1 = restrictTrajectory gamma query)
    (view : Definition43CMoleculePrefixView N)
    (witness : Definition43HistoryReductionWitness (tau := tau) history view)
    (noTerminal : ∀ extension : RawTrajectory d N,
      restrictTrajectory extension query = history.1 → ¬ CollisionAt epsilon extension query)
    (Lambda Gamma : ℕ) (nonempty : 1 ≤ N) (lambdaPositive : 1 ≤ Lambda)
    (error : ¬ Nonempty (Definition46ClusterPartitionWitness Lambda Gamma view)) :
    ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma := by
  intro caps
  apply error
  exact section15Definition46Partition_of_component_bounds nonempty Lambda Gamma view
    (section15HistoryWitness_component_bounds_of_word_caps regular history historyEq
      view witness noTerminal Lambda Gamma lambdaPositive caps)

/-- Genuine error membership forces a component-cap violation of the SAME
actual E strict word. The selected reduction comes from the context's
semantic soundness, never from an assumed oracle/candidate identification. -/
theorem section15Definition46Error_actual_word_bad
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (initial : Configuration d N) (nonempty : 1 ≤ N) (lambdaPositive : 1 ≤ Lambda)
    (regular : RegularTrajectoryOn epsilon
      (context.extendedRealization.certificate initial).trajectory tau)
    (noTerminal : ∀ extension : RawTrajectory d N,
      restrictTrajectory extension tau = (definition46ExtendedHistory context initial).1 →
        ¬ CollisionAt epsilon extension tau)
    (error : initial ∈ definition46ErrorDomain context) :
    ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma := by
  intro caps
  apply error
  let oracle := context.truncation.toDefinition43TruncationContext.reductionOracle
  obtain ⟨witness⟩ := context.truncation.reduction_semantically_sound tau
    (definition46ExtendedHistory context initial)
    (definition46ExtendedReductionView context initial)
    (oracle.selected_reduces tau (definition46ExtendedHistory context initial))
  exact section15Definition46Partition_of_component_bounds nonempty Lambda Gamma
    (definition46ExtendedReductionView context initial)
    (section15HistoryWitness_component_bounds_of_word_caps regular
      (definition46ExtendedHistory context initial) rfl
      (definition46ExtendedReductionView context initial) witness noTerminal
      Lambda Gamma lambdaPositive caps)

/-- The endpoint condition can be stated on the original E state itself.
Its pointwise absence of radius contact excludes every extension's terminal
event, so the original error set yields the actual bad-word premise. -/
theorem section15Definition46Error_actual_word_bad_of_noContact
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (initial : Configuration d N) (nonempty : 1 ≤ N) (lambdaPositive : 1 ≤ Lambda)
    (regular : RegularTrajectoryOn epsilon
      (context.extendedRealization.certificate initial).trajectory tau)
    (noContact : ∀ first second : Fin N,
      dist (position ((context.extendedRealization.certificate initial).trajectory tau first))
        (position ((context.extendedRealization.certificate initial).trajectory tau second)) ≠ epsilon)
    (error : initial ∈ definition46ErrorDomain context) :
    ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma := by
  apply section15Definition46Error_actual_word_bad context initial nonempty lambdaPositive regular _ error
  intro extension equal collision
  obtain ⟨first, second, normal, pairCollision⟩ := collision
  have contact := contactAtNormal_dist context.truncation.epsilon_pos.le pairCollision.precollisional.2.1
  have same : TrajectoryPrefixEquivalent tau extension
      (context.extendedRealization.certificate initial).trajectory := equal
  have endpoint := (trajectoryPrefixEquivalent_iff.mp same) tau le_rfl
  rw [endpoint] at contact
  exact noContact first second contact

end
end Boltzmann.HardSphere
