module

public import Boltzmann.HardSphere.Section15ActualComponentCollisionBound
public import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph
public import Boltzmann.Molecule.Cutting.Section15BadPrefixAfterEvent

/-!
# The actual G bound for a genuine original-history prefix component

Source: (5.96)--(5.97), printed pages 59--60, and Proposition 15.2,
printed page 179. The no-terminal-collision comparison and the canonical
strict event enumeration identify the actual E collision graph with its
original ordered word. Component edge and particle counts are transported
through that SAME graph isomorphism.

The after-event endpoint is the genuine collision-free midpoint already
constructed from the complete original history. Consequently the final
bound applies to the literal prefix take(i+1), including the selected
event. It requires no grid reduction, free continuation, prescribed
indicator, or almost-everywhere specialization. In particular it does not
assert physical realizability for every term of the enlarged (3.20) sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn
noncomputable section
open Classical Boltzmann.Molecule Boltzmann.Combinatorics Section15
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)

/-- The actual closed event graph at a noncollision endpoint is the
original canonical strict word graph, with every particle label fixed. -/
def section15ClosedWordGraphIso (noTerminal : ¬ CollisionAt epsilon gamma query) :
    @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon gamma query)
      (Fin N) (Fin regular.strictPastCollisionOrderedPairs.length)
      inferInstance (closedOccurrenceFintype regular) inferInstance inferInstance
      (@closedCollisionEventGraph d N epsilon gamma query (closedOccurrenceFintype regular))
      (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs) := by
  letI := closedOccurrenceFintype regular
  letI := regular.strictPastCollisionOccurrenceFintype
  exact (closedCollisionEventGraphIsoStrict_of_not_terminalCollision noTerminal
    (closedOccurrenceFintype regular) regular.strictPastCollisionOccurrenceFintype).trans
    regular.strictPastCollisionEventGraphIso

/-- Physical particle identities are unchanged by the comparison. -/
theorem section15ClosedWordGraphIso_vertexEquiv
    (noTerminal : ¬ CollisionAt epsilon gamma query) :
    letI := closedOccurrenceFintype regular
    (regular.section15ClosedWordGraphIso noTerminal).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The original G bound for each component of the SAME actual strict
word. A single physical witness suffices; no statement about Q support is
used or needed for this finite combinatorial cardinality. -/
theorem section15StrictWordComponent_collision_bound
    {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
    (actual : gamma = certificate.trajectory)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (input : SubintervalSubsystemBFKInput) (dimension : 2 ≤ d) (particle : Fin N) :
    (Fintype.card ((orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).ComponentEdge
      ((orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).componentOf particle)) : ℝ) ≤
      moleculeCollisionBound
        (Fintype.card ((orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).ComponentVertex
          ((orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).componentOf particle))) := by
  subst gamma
  letI := closedOccurrenceFintype regular
  let iso := regular.section15ClosedWordGraphIso noTerminal
  let component := (@closedCollisionEventGraph d N epsilon certificate.trajectory query _).componentOf particle
  have bound := section15ActualComponent_collision_bound certificate input dimension component
  have edges := iso.componentEdge_card_eq component
  have vertices := Fintype.card_congr (iso.componentSubgraphVertexEquiv component)
  have sameComponent : iso.componentEquiv component =
      (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).componentOf particle := by
    simpa only [iso, section15ClosedWordGraphIso_vertexEquiv, Equiv.refl_apply] using
      iso.componentEquiv_componentOf particle
  rw [sameComponent] at edges vertices
  rw [edges, vertices] at bound
  exact bound

/-- Every selected actual event, in particular the first bad event, has
an including-event prefix whose SAME original particle component obeys G.
No collision after the prefix is imported into the selected component. -/
theorem section15AfterEventComponent_collision_bound
    {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
    (actual : gamma = certificate.trajectory)
    (index : Fin regular.strictPastCollisionCount)
    (input : SubintervalSubsystemBFKInput) (dimension : 2 ≤ d) (particle : Fin N) :
    (Fintype.card ((orderedPhysicalCollisionWordGraph
      (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).ComponentEdge
      ((orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).componentOf particle)) : ℝ) ≤
      moleculeCollisionBound
        (Fintype.card ((orderedPhysicalCollisionWordGraph
          (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).ComponentVertex
          ((orderedPhysicalCollisionWordGraph
            (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).componentOf particle))) := by
  have bound := (regular.section15AfterEventRegular index).section15StrictWordComponent_collision_bound
    certificate actual (regular.section15AfterEventQuery_noCollision index) input dimension particle
  rw [regular.section15AfterEventQuery_word index] at bound
  exact bound

end
end Boltzmann.HardSphere.RegularTrajectoryOn
