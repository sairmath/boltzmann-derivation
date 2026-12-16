module

public import Boltzmann.Molecule.IndependentRegularStateAtomTimes
public import Boltzmann.HardSphere.Definition53DisjointPhysicalInitialBottomAE
public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.HardSphere.Section5PhysicalClusterProductTrajectory

/-!
# Actual C-event times of disjoint physical clusters are distinct almost everywhere

The proved independent-bottom time separation is pulled through the genuine
disjoint physical coordinate chart. Both actual reduction witnesses remain
universally quantified AFTER the original full-input AE quantifier. Their
bottom coordinates and regularity are proved by the existing physical
initial-condition and actual collision lemmas. The common source layer
makes the absolute clock shifts equal, so the literal local event times
are distinct too.

A finite intersection applies this to every pair of original reconstructed
clusters, before choosing any family of reduction witnesses. This supplies
the time-separation step for the actual cluster product; it does not itself
assemble a global admissibility or original mixed-reduction certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- ONE original physical-input AE set separates all original atom times
of BOTH arbitrary actual reduction witnesses on a genuine disjoint pair. -/
theorem ae_definition53DisjointReductionWitnesses_all_atom_times_ne
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (firstWitness : Definition53MoleculeReductionWitness truncated molecules.first initial)
        (secondWitness : Definition53MoleculeReductionWitness truncated molecules.second initial)
        (firstAtom : molecules.first.data.incidence.Atom)
        (secondAtom : molecules.second.data.incidence.Atom),
        firstWitness.reduction.events.eventTime firstAtom ≠
          secondWitness.reduction.events.eventTime secondAtom := by
  let firstSchedule := molecules.first.wellFormed.parentAcyclic.definition73AtomLinearization
  let secondSchedule := molecules.second.wellFormed.parentAcyclic.definition73AtomLinearization
  let firstPresentations := molecules.first.wellFormed.definition73AtomBranchPresentationFamily
  let secondPresentations := molecules.second.wellFormed.definition73AtomBranchPresentationFamily
  let firstOrigin : ℝ := ((molecules.first.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let secondOrigin : ℝ := ((molecules.second.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have bottomGood := ae_definition73IndependentRegularStates_all_atom_times_ne
    firstSchedule secondSchedule
    molecules.first.wellFormed.linePathWellFormed
    molecules.second.wellFormed.linePathWellFormed
    firstPresentations secondPresentations hd hepsilon
  have physicalGood := ae_definition53DisjointPhysicalInitialBottom_of_ae
    molecules firstOrigin secondOrigin bottomGood
  filter_upwards [physicalGood] with initial good
  intro firstWitness secondWitness firstAtom secondAtom same
  have firstBoundary := firstWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  have secondBoundary := secondWitness.absoluteClockBottomPhases_eq_physicalInitialBottom
  rw [firstWitness.realClockOrigin_eq_source] at firstBoundary
  rw [secondWitness.realClockOrigin_eq_source] at secondBoundary
  have different := good
    (firstWitness.reduction.absoluteClockEdgePhase, firstWitness.reduction.absoluteClockAtomTimes)
    (secondWitness.reduction.absoluteClockEdgePhase, secondWitness.reduction.absoluteClockAtomTimes)
    firstBoundary secondBoundary
    (firstWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      firstPresentations molecules.first.isCMolecule)
    (secondWitness.reduction.absoluteClock_regularContact_of_isCMolecule
      secondPresentations molecules.second.isCMolecule)
    firstAtom secondAtom
  apply different
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
    AssociatedTopologicalReduction.realClockOrigin, molecules.first.lowestLayer_eq,
    molecules.second.lowestLayer_eq, same]

/-- One original full-input exceptional set works for ALL distinct actual
clusters, arbitrary actual reduction witnesses and their original C-atoms. -/
theorem ae_definition57PhysicalClusterProduct_cluster_atom_times_ne
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (first second : Definition57ExactCluster M.molecule), first ≠ second →
        ∀ (firstWitness : Definition53MoleculeReductionWitness truncated
            (boundary.clusters.molecule first) initial)
          (secondWitness : Definition53MoleculeReductionWitness truncated
            (boundary.clusters.molecule second) initial)
          (firstAtom : (boundary.clusters.molecule first).data.incidence.Atom)
          (secondAtom : (boundary.clusters.molecule second).data.incidence.Atom),
          firstWitness.reduction.events.eventTime firstAtom ≠
            secondWitness.reduction.events.eventTime secondAtom := by
  rw [ae_all_iff]
  intro first
  rw [ae_all_iff]
  intro second
  by_cases different : first = second
  · exact Filter.Eventually.of_forall (fun _ h => (h different).elim)
  have disjoint : Disjoint (boundary.clusters.molecule first).particleSet
      (boundary.clusters.molecule second).particleSet := by
    have disjoint := (definition57PhysicalClusterSubsets M boundary).pairwise_disjoint
      (Fintype.equivFin _ first) (Fintype.equivFin _ second)
      (fun same => different ((Fintype.equivFin _).injective same))
    simpa only [definition57PhysicalClusterSubsets, Equiv.symm_apply_apply] using disjoint
  let pair : Definition53DisjointMoleculePair N ell :=
    ⟨boundary.clusters.molecule first, boundary.clusters.molecule second, disjoint⟩
  filter_upwards [ae_definition53DisjointReductionWitnesses_all_atom_times_ne
    truncated pair hd hepsilon] with initial good
  intro _
  exact good

end

end Boltzmann.HardSphere
