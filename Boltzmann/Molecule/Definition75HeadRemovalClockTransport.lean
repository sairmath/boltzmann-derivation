module

public import Boltzmann.Molecule.Definition75HeadRemovalCollisionContinuation
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# Canonical smallest-atom removal in the unchanged real clock origin

Locked source: arXiv:2408.07818v3, COMPLETE Definitions 3.7 and
3.15--3.17 including Footnote 6, printed pages 27 and 29--30, and
Definition 7.3, Remark 7.4 and Proposition 7.5, printed pages 64--67.
The virtual outgoing phase in (7.14)--(7.16) is measured from the same
origin as the original phase, not from the time of the removed head.

The actual retained-state map commutes with BOTH directions of the existing
simultaneous all-edge/real-time clock equivalence. Every target edge uses
its literal upper representative; every target atom uses its original
retained clock. No equality between lower and upper head phases, regularity,
chronology, or phase/time compatibility is assumed for these identities.

The final theorem applies the existing complete collision-germ equivalence
to the inverse-clock states. Its strict cutoff is the ORIGINAL head time
less than origin plus the nonnegative local query. Parent-time order is
preserved by subtracting the same origin. There is no assertion that the
head is earliest among all original clocks, or that the chosen origin is
the head clock. Instantiating the origin with ((ellLo : Real) - 1) * tau
therefore gives the actual associated-reduction clock without changing it.

The existing removal input retains source well-formedness, fullness and
zero schedule index; all real origins/diameters, dimensions, empty lines
and an atom-free target remain included. The collision conclusion retains
the incoming value, exactly two discontinuities and outgoing right germ,
with the literal particle-count cast. No whole time-domain, target
regularity, prescribed-flow equality, oracle acceptance, mixed raw/all-O
gate identification or physical-indicator recursion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {source : MoleculeData} {d : ℕ}
  (input : Definition75SmallestAtomRemovalInput source)

/-- Literal upper-representative phases and retained clocks commute with
the actual forward clock equivalence, for every real origin and state. -/
theorem retainedAssociatedVariablesTransport_clockOrigin
    (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    input.retainedAssociatedVariablesTransport
        (definition73AllEdgeClockOriginMeasurableEquiv origin state) =
      definition73AllEdgeClockOriginMeasurableEquiv origin
        (input.retainedAssociatedVariablesTransport state) := by
  apply Prod.ext
  · funext targetEdge
    obtain ⟨edge, rfl⟩ := input.deletion.upperRepresentativeEdgeEquiv.surjective targetEdge
    change input.deletion.upperRepresentativePhaseTransport
        (fun sourceEdge => Kinetic.freeTransport (-origin) (state.1 sourceEdge))
        (input.deletion.edgeMap edge.1) =
      Kinetic.freeTransport (-origin)
        (input.deletion.upperRepresentativePhaseTransport state.1
          (input.deletion.edgeMap edge.1))
    rw [input.deletion.upperRepresentativePhaseTransport_apply_edgeMap,
      input.deletion.upperRepresentativePhaseTransport_apply_edgeMap]
  · funext atom
    change (input.retainedAssociatedVariablesTransport
        (definition73AllEdgeClockOriginMeasurableEquiv origin state)).2 atom =
      (input.retainedAssociatedVariablesTransport state).2 atom + origin
    rw [input.retainedAssociatedVariablesTransport_time,
      input.retainedAssociatedVariablesTransport_time]
    rfl

/-- The SAME canonical map commutes with the inverse clock equivalence;
the target uses the original real origin, never a new head-time origin. -/
theorem retainedAssociatedVariablesTransport_clockOrigin_symm
    (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    input.retainedAssociatedVariablesTransport
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state) =
      (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
        (input.retainedAssociatedVariablesTransport state) := by
  apply (definition73AllEdgeClockOriginMeasurableEquiv
    (d := d) (M := input.deletionTarget.incidence) origin).injective
  rw [MeasurableEquiv.apply_symm_apply]
  simpa only [MeasurableEquiv.apply_symm_apply] using
    (input.retainedAssociatedVariablesTransport_clockOrigin origin
      ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state)).symm

/-- The actual inverse-clock assemblies have the same complete collision
of the literal relabeled pair strictly after the ORIGINAL head clock.
The cutoff is stated before subtraction of the common real origin. -/
theorem particlePairCollisionAt_retained_clockOrigin_symm_iff_after_head
    (labels : NormalizedLineLabeling source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (origin : ℝ) (query : ℝ≥0)
    (hafter : state.2 input.currentAtom < origin + (query : ℝ))
    (epsilon : ℝ) (pair : DistinctParticlePair source.incidence.lineCount) :
    let sourceState := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    let targetState := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
      (input.retainedAssociatedVariablesTransport state)
    ParticlePairCollisionAt epsilon
        (input.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          labels sourceState.1 sourceState.2) query pair ↔
      ParticlePairCollisionAt epsilon
        (input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
          (input.deletion.definition73TransportNormalizedLineLabeling labels)
          targetState.1 targetState.2) query
        (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair) := by
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have shiftedOrder : ∀ parent child, source.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child parentRelation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (horder parent child parentRelation) origin
  have shiftedAfter : shifted.2 input.currentAtom < (query : ℝ) := by
    change state.2 input.currentAtom - origin < (query : ℝ)
    linarith
  have collision := input.particlePairCollisionAt_retained_iff_after_head
    labels shifted shiftedOrder query shiftedAfter epsilon pair
  dsimp only [shifted] at collision
  rw [input.retainedAssociatedVariablesTransport_clockOrigin_symm] at collision
  exact collision

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
