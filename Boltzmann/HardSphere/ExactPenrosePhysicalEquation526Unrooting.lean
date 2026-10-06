module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Carrier
public import Boltzmann.HardSphere.SingleLayerUnrootingRecovery

/-!
# Canonical unrooting of the retained equation-(5.26) coordinate

The retained molecule printed in equation (5.26) has intrinsic root labels
exactly `[1,s]`.  Replacing those root markers by the unique physical top
layer gives a canonical section of the external rerooting operation.  This
file defines that canonical candidate and proves exact physical recovery of
the printed retained coordinate.

The candidate is not asserted to be the historical retained restriction of
an arbitrary split.  Such an identification requires a separate source
normalization or creation/reconstruction theorem.

No disjoint-union molecule, creation trace, pair coverage, or reverse
faithfulness theorem is constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation526PhysicalPairRepresentative

variable {N ell s : ℕ} {parameters : Definition57Parameters}

/-- The common exact Definition-5.7 conditions carried by either branch of
the untagged retained regular/error union. -/
theorem retained_exactCommonRepresentativeConditions
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition57ExactCommonRepresentativeConditions parameters ell s
      pair.retained.1 := by
  rcases pair.retained.2 with regular | error
  · exact regular.1.1
  · exact error.1.1

/-- The retained coordinate is supported on the printed single layer. -/
theorem retained_isSingleLayerAt
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition57IsSingleLayerAt ell pair.retained.1 :=
  pair.retained_exactCommonRepresentativeConditions.2.1

/-- The retained coordinate has exactly the printed root-label interval. -/
theorem retained_rootLabelSet_eq
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retained.1.labels.rootLabelSet pair.retained.1.data.layers =
      Finset.Icc 1 s :=
  pair.retained_exactCommonRepresentativeConditions.2.2.1

/-- Canonical section candidate before external `[1,s]` rerooting: all root
sentinels are replaced by the unique physical top layer.  No claim identifies
this candidate with the historical retained restriction of a split. -/
def retainedBeforeExternalReroot
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) : LabeledMolecule :=
  definition57UnrootLabeledMolecule pair.retained.1

@[simp]
theorem retainedBeforeExternalReroot_labelSet
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retainedBeforeExternalReroot.labels.labelSet =
      pair.retained.1.labels.labelSet :=
  rfl

@[simp]
theorem retainedBeforeExternalReroot_rootLabelSet
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retainedBeforeExternalReroot.labels.rootLabelSet
        pair.retainedBeforeExternalReroot.data.layers = ∅ :=
  definition57UnrootLabeledMolecule_rootLabelSet pair.retained.1

/-- The pre-reroot candidate remains supported on the same single layer. -/
theorem retainedBeforeExternalReroot_isSingleLayerAt
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition57IsSingleLayerAt ell pair.retainedBeforeExternalReroot :=
  (definition57UnrootLabeledMolecule_isSingleLayerAt_iff
    pair.retained.1 ell).mpr pair.retained_isSingleLayerAt

/-- Unrooting does not introduce initial links. -/
@[simp]
theorem retainedBeforeExternalReroot_linkCount_eq_zero
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retainedBeforeExternalReroot.data.incidence.linkCount = 0 :=
  pair.retained_linkCount_eq_zero

/-- The pre-reroot retained labels and discarded labels are disjoint. -/
theorem retainedBeforeExternalReroot_labels_disjoint_discarded
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Disjoint pair.retainedBeforeExternalReroot.labels.labelSet
      pair.discarded.labels.labelSet := by
  rw [retainedBeforeExternalReroot_labelSet,
    pair.discarded_labels_eq_complement]
  exact Finset.disjoint_sdiff

/-- The pre-reroot retained labels together with the discarded labels cover
the complete printed ambient particle interval. -/
theorem retainedBeforeExternalReroot_labels_union_discarded
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retainedBeforeExternalReroot.labels.labelSet ∪
        pair.discarded.labels.labelSet =
      Finset.Icc 1 N := by
  rw [retainedBeforeExternalReroot_labelSet,
    pair.discarded_labels_eq_complement, Finset.union_comm]
  exact Finset.sdiff_union_of_subset pair.retained_labels_subset

/-- Rerooting the pre-reroot candidate by `[1,s]` recovers the printed
retained molecule up to a complete all-label-preserving isomorphism. -/
def retainedPhysicalIsoRerootBeforeExternal
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    PhysicalLabeledMoleculeIso pair.retained.1
      (definition57RerootLabeledMolecule
        pair.retainedBeforeExternalReroot (Finset.Icc 1 s)) :=
  definition57PhysicalLabeledMoleculeIsoUnrootReroot
    pair.retained.1 pair.retained_isSingleLayerAt (Finset.Icc 1 s)
      pair.retained_rootLabelSet_eq.symm

end Definition510Equation526PhysicalPairRepresentative

end

end Boltzmann.HardSphere
