module

public import Boltzmann.Molecule.Section5OriginalAtomGateMeasurability
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# The actual C-reduction history gate reads original atom times

Reuse the existing assembled strict-event graph and the proved recovery of
the same actual closed trajectory. Its original C-atoms compute the actual
finite-history cap/rank gate at every query in the original closed window.
No graph alignment, terminal exclusion or governing compatibility is an
input. Query-time collisions are excluded and zero-time collisions retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Classical Set Boltzmann.HardSphere Boltzmann.Combinatorics RawIncidence
open scoped NNReal
noncomputable section
attribute [local instance] Fintype.ofFinite

/-- The actual chronological word graph is isomorphic to the literal
original strict-past C-atom graph, with every physical vertex fixed. -/
def section5HistoryWordGraphIso_originalAtoms
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (onlyC : data.incidence.IsCMolecule)
    (query : ℝ≥0) (bounded : query ≤ associatedTransportTime data tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    : FiniteUndirectedMultigraphIso
      (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
      (definition73StrictCollisionAtomPhysicalGraph reduction.lineParticleEquiv
        reduction.moleculeWellFormed.definition73AtomBranchPresentationFamily
        (fun atom => (reduction.events.eventTime atom : ℝ)) query) := by
  let path := reduction.moleculeWellFormed.linePathWellFormed
  let presentations := reduction.moleculeWellFormed.definition73AtomBranchPresentationFamily
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (reduction.localClockEdgePhase, fun atom => (reduction.events.eventTime atom : ℝ))
  have contact : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon reduction.realClockOrigin state).mp
    exact reduction.absoluteClock_regularContact_of_isCMolecule presentations onlyC atom
  have order : ∀ parent child, data.incidence.Parent parent child → state.2 child < state.2 parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (reduction.parent_time_order relation)
  have injective : Function.Injective state.2 := by
    intro first second equal
    exact reduction.eventTime_injective_of_isCMolecule onlyC (NNReal.coe_injective equal)
  have history : TrajectoryPrefixEquivalent query gamma
      (path.definition73AssembledTrajectory reduction.lineParticleEquiv state.1 state.2) := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time before
    exact reduction.eqOn_definition73AssembledTrajectory_localClock
      ⟨zero_le, before.trans bounded⟩
  letI := regular.strictPastCollisionOccurrenceFintype
  letI := path.definition73AssembledStrictCollisionOccurrenceFintype
    reduction.lineParticleEquiv presentations reduction.epsilon_pos state contact order injective query
  let comparison := regular.strictPastCollisionEventGraphIso.symm.trans
    ((history.strictCollisionEventGraphIso epsilon regular.strictPastCollisionOccurrenceFintype
      (path.definition73AssembledStrictCollisionOccurrenceFintype
        reduction.lineParticleEquiv presentations reduction.epsilon_pos state contact order injective query)).trans
      (path.definition73AssembledStrictCollisionEventGraphIso
        reduction.lineParticleEquiv presentations reduction.epsilon_pos state contact order injective query))
  exact comparison

/-- The literal original C-atoms of an actual C reduction compute its
regular strictly-past history gate throughout the original closed window. -/
theorem section5FiniteHistoryGate_iff_originalAtoms
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (onlyC : data.incidence.IsCMolecule)
    (query : ℝ≥0) (bounded : query ≤ associatedTransportTime data tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin data.incidence.lineCount) :
    regular.section4FiniteHistoryGate reading Lambda Gamma first second ↔
      Section4UnlayeredGraphGate
        (definition73StrictCollisionAtomPhysicalGraph reduction.lineParticleEquiv
          reduction.moleculeWellFormed.definition73AtomBranchPresentationFamily
          (fun atom => (reduction.events.eventTime atom : ℝ)) query)
        reading Lambda Gamma first second := by
  exact section4UnlayeredGraphGate_iso_iff
    (reduction.section5HistoryWordGraphIso_originalAtoms onlyC query bounded regular)
    reading Lambda Gamma first second

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
