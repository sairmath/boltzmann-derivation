module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixSelection
public import Boltzmann.HardSphere.CanonicalCollisionWordHorizonPrefix
public import Boltzmann.HardSphere.ExtendedDynamics

/-!
# First bad prefix of the same actual E collision history

Source: Definition 4.6 and the Section 15 rank-window selection. The
selected event belongs to the same certified E trajectory. Its time and
physical pair are the original sorted collision witnesses, and every
earlier event remains at its original index. The incoming strict word at
the selected event is exactly the prefix before that event; the bad
prefix includes that actual event as its next edge.

Regularity and violation of the original complete strict-word component
caps are explicit inputs. No AE theorem is applied at a selected time.
This does not prove the error-domain-to-violation bridge, construct the
prescribed molecule of the selected closed prefix, or remove any terminal
event from an independently supplied closed history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

/-- At an original event time, exactly the original lower indices precede
the query; this is an equality of actual counts, not a matching premise. -/
theorem RegularTrajectoryOn.section15_count_before_event
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (index : Fin regular.strictPastCollisionCount) :
    (regular.mono (regular.strictPastCollisionTime_spec index).2.le).strictPastCollisionCount =
      index.val := by
  let earlier := regular.mono (regular.strictPastCollisionTime_spec index).2.le
  change earlier.strictPastCollisionTimeFinset.card = index.val
  rw [earlier.strictPastCollisionTimeFinset_eq_filter_of_le regular
    (regular.strictPastCollisionTime_spec index).2.le]
  exact finiteTouchRank_orderEmbOfFin regular.strictPastCollisionTimeFinset index

/-- The actual incoming collision word at the selected original time is
the literal prefix before that original index, with all labels fixed. -/
theorem RegularTrajectoryOn.section15_word_before_event
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (index : Fin regular.strictPastCollisionCount) :
    (regular.mono (regular.strictPastCollisionTime_spec index).2.le).strictPastCollisionOrderedPairs =
      regular.strictPastCollisionOrderedPairs.take index.val := by
  have equal := (regular.mono (regular.strictPastCollisionTime_spec index).2.le).strictPastCollisionOrderedPairs_eq_take_of_le
    regular (regular.strictPastCollisionTime_spec index).2.le
  rw [regular.section15_count_before_event index] at equal
  exact equal

/-- Select the genuine first bad E event and derive its rank-window OR
particle-cap alternative. The doubled bounds concern exactly the component
of its original first particle in the actual prefix including that event. -/
theorem section15ExtendedHistory_first_bad_prefix
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda) (gammaPositive : 1 ≤ Gamma)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma) :
    ∃ index : Fin regular.strictPastCollisionCount,
      regular.strictPastCollisionTime index < query ∧
      (∃ normal : Velocity d, CollisionAtPair epsilon certificate.trajectory
        (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2 normal) ∧
      (∀ earlier ≤ index.val,
        (orderedPhysicalCollisionWordGraph
          (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
      let graph := orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))
      let particle := (regular.strictPastCollisionOrderedPair index).1.1
      Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ≤ 2 * Lambda ∧
        (graph.componentSubgraph (graph.componentOf particle)).circuitRank ≤ 2 * (Gamma : ℤ) ∧
        (Lambda < Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ∨
          (Gamma : ℤ) < (graph.componentSubgraph (graph.componentOf particle)).circuitRank) := by
  obtain ⟨wordIndex, before, bounds⟩ := section15Word_first_bad_prefix
    regular.strictPastCollisionOrderedPairs Lambda Gamma lambdaPositive gammaPositive bad
  let index := Fin.cast regular.strictPastCollisionOrderedPairs_length wordIndex
  refine ⟨index, (regular.strictPastCollisionTime_spec index).2,
    regular.strictPastCollisionOrderedPair_collision index, before, ?_⟩
  dsimp only at bounds ⊢
  rw [regular.strictPastCollisionOrderedPairs_get] at bounds
  exact bounds

end
end Boltzmann.HardSphere
