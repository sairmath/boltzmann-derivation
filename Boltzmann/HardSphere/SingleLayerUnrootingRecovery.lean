module

public import Boltzmann.HardSphere.SingleLayerRerootingRecovery

/-!
# Exact recovery after unrooting a single-layer molecule

The retained coordinate printed in equation (5.26) records a prescribed set
of physical particle labels as roots.  To reconstruct the pre-rerooted
created molecule, first replace every root sentinel by the unique physical
top layer.  This file defines that operation as rerooting by the empty label
set and proves that rerooting the result by the original intrinsic root-label
set recovers the complete physical labeled-molecule structure.

The theorem is local to one molecule.  It constructs no disjoint union with a
discarded molecule and makes no pair-coverage or recombination claim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Remove every root marker from a labeled molecule.  Every particle line
then finishes at the top physical layer, while incidence, starts, links, and
physical labels remain unchanged. -/
def definition57UnrootLabeledMolecule (M : LabeledMolecule) :
    LabeledMolecule :=
  definition57RerootLabeledMolecule M ∅

@[simp]
theorem definition57UnrootLabeledMolecule_labelSet
    (M : LabeledMolecule) :
    (definition57UnrootLabeledMolecule M).labels.labelSet =
      M.labels.labelSet :=
  rfl

@[simp]
theorem definition57UnrootLabeledMolecule_rootLabelSet
    (M : LabeledMolecule) :
    (definition57UnrootLabeledMolecule M).labels.rootLabelSet
        (definition57UnrootLabeledMolecule M).data.layers = ∅ := by
  rw [definition57UnrootLabeledMolecule,
    definition57RerootLabeledMolecule_rootLabelSet]
  exact Finset.empty_inter _

/-- Unrooting preserves the exact one-layer support predicate. -/
theorem definition57UnrootLabeledMolecule_isSingleLayerAt_iff
    (M : LabeledMolecule) (ell : ℕ) :
    Definition57IsSingleLayerAt ell (definition57UnrootLabeledMolecule M) ↔
      Definition57IsSingleLayerAt ell M :=
  definition57RerootLabeledMolecule_isSingleLayerAt_iff M ∅ ell

/-- Once a final root-label set is fixed, an earlier rerooting operation is
definitionally invisible up to the identity physical isomorphism. -/
def definition57PhysicalLabeledMoleculeIsoRerootAfterReroot
    (M : LabeledMolecule) (firstRoots finalRoots : Finset ℕ) :
    PhysicalLabeledMoleculeIso
      (definition57RerootLabeledMolecule M finalRoots)
      (definition57RerootLabeledMolecule
        (definition57RerootLabeledMolecule M firstRoots) finalRoots) := by
  change PhysicalLabeledMoleculeIso
    (definition57RerootLabeledMolecule M finalRoots)
    (definition57RerootLabeledMolecule M finalRoots)
  exact PhysicalLabeledMoleculeIso.refl _

/-- On a single physical layer, unrooting and then restoring exactly the
intrinsic root-label set recovers the original complete physical molecule. -/
def definition57PhysicalLabeledMoleculeIsoUnrootRerootByRootLabelSet
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M) :
    PhysicalLabeledMoleculeIso M
      (definition57RerootLabeledMolecule
        (definition57UnrootLabeledMolecule M)
        (M.labels.rootLabelSet M.data.layers)) :=
  (definition57PhysicalLabeledMoleculeIsoRerootByRootLabelSet
      M hsingle).trans
    (definition57PhysicalLabeledMoleculeIsoRerootAfterReroot
      M ∅ (M.labels.rootLabelSet M.data.layers))

/-- Explicit-set form of single-layer unroot/reroot recovery. -/
def definition57PhysicalLabeledMoleculeIsoUnrootReroot
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (rootLabels : Finset ℕ)
    (hrootLabels : rootLabels =
      M.labels.rootLabelSet M.data.layers) :
    PhysicalLabeledMoleculeIso M
      (definition57RerootLabeledMolecule
        (definition57UnrootLabeledMolecule M) rootLabels) := by
  subst rootLabels
  exact definition57PhysicalLabeledMoleculeIsoUnrootRerootByRootLabelSet
    M hsingle

end

end Boltzmann.HardSphere
