module

public import Boltzmann.HardSphere.ExactPenroseEquation510BoundedDomain
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RetainedNormalization
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526SplitBoundary
public import Boltzmann.Molecule.ODeletionGlobalConfluence

/-!
# Canonical equation-(5.10) boundaries on the regular equation-(5.26) split image

An explicit physical equation-(5.26) split supplies a retained molecule that
is completely O-deletable.  On the regular branch, its exact Definition-5.7
certificate supplies the one-layer carrier, while the split supplies the
ambient label bound.  These data construct the canonical equation-(5.10)
carrier boundary without choosing deletion data for any molecule outside the
actual split image.

For two regular split endpoints, proved global O-deletion confluence supplies
the endpoint-local canonical docking witness.  This module makes no coverage
claim for arbitrary static exact-`F` representatives.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The one-layer recurrence carrier represented by the regular retained
coordinate of an explicit physical equation-(5.26) split. -/
def definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots) :
    Definition57OneLayerMolecule ell where
  molecule := split.realization.retainedWithExternalRoots
  layer_positive := regular.1.1.1
  lowestLayer_eq := regular.1.1.2.1.1
  highestLayer_eq := regular.1.1.2.1.2

private theorem
    definition510Equation526PhysicalRegularSplitRetained_labelBounds
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots)
    (line :
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular).molecule.data.incidence.Line) :
    (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular).molecule.labels line ∈ Finset.Icc 1 N := by
  apply split.realization.retainedWithExternalRoots_labelSet_subset_full
  exact (LineLabeling.mem_labelSet _ _).mpr ⟨line, rfl⟩

/-- The canonical equation-(5.10) carrier boundary on one regular retained
split output, constructed from its support-relative complete O-deletion and
its literal ambient label realization. -/
noncomputable def
    definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots) :
    Definition57ExactEquation510CarrierBoundary N ell
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular) :=
  definition57ExactCanonicalCarrierBoundary_of_labels
    (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular)
    (Classical.choice
      split.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty)
    (definition510Equation526PhysicalRegularSplitRetained_labelBounds
      split regular)
    split.realization.retainedWithExternalRoots.labels.injective

/-- Proved global confluence supplies endpoint-local canonical docking for
two regular retained outputs of explicit physical equation-(5.26) splits.
Both deletion choices are confined to those two actual split endpoints. -/
noncomputable def
    definition510Equation526PhysicalRegularSplitRetainedCanonicalDockingWitnessAt
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceSplit targetSplit :
      Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N)
    (sourceRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s
      sourceSplit.realization.retainedWithExternalRoots)
    (targetRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s
      targetSplit.realization.retainedWithExternalRoots)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        sourceSplit sourceRegular).molecule
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        targetSplit targetRegular).molecule) :
    Definition57ExactCanonicalDockingWitnessAt
      (Classical.choice
        sourceSplit.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty)
      (Classical.choice
        targetSplit.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty)
      relabeling :=
  definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved
    (Classical.choice
      sourceSplit.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty)
    (Classical.choice
      targetSplit.realization.retainedWithExternalRoots_allODeletedCMolecule_nonempty)
    relabeling

end

end Boltzmann.HardSphere
