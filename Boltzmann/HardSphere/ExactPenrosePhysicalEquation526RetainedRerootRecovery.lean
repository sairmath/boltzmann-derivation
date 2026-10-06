module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction
public import Boltzmann.HardSphere.SingleLayerRerootingRecovery

/-!
# Exact retained-reroot recovery boundary for physical equation (5.26)

The retained coordinate printed in equation (5.26) is obtained by declaring
the external physical labels `[1,s]` to be roots.  On a single physical layer,
this operation preserves the pre-rerooted retained molecule exactly when
`[1,s]` was already its intrinsic root-label set.  This file proves that
necessary-and-sufficient condition under the label-occurrence hypothesis that
is available for every retained restriction realization.

This criterion is weaker and more exact than requiring every retained line to
be a root.  It also separates two facts that must not be conflated: the printed
retained coordinate is always stable under a second rerooting by `[1,s]`, but
the pre-rerooted retained restriction is recoverable only under the explicit
stability predicate below.

No physical equation-(5.25) source is asserted to satisfy this predicate, and
no inverse gluing or equation-(5.26) pair-faithfulness theorem is claimed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Exact single-layer recovery criterion -/

/-- If every prescribed root label occurs in a single-layer labeled molecule,
then physical recoverability after rerooting is equivalent to exact agreement
between the prescribed and original intrinsic root-label sets.

The occurrence premise removes irrelevant labels outside the molecule. -/
theorem definition57PhysicalLabeledMoleculeEquivalent_reroot_iff_rootLabelSet
    {ell : ℕ} (M : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell M)
    (rootLabels : Finset ℕ)
    (hsubset : rootLabels ⊆ M.labels.labelSet) :
    PhysicalLabeledMoleculeEquivalent M
        (definition57RerootLabeledMolecule M rootLabels) ↔
      rootLabels = M.labels.rootLabelSet M.data.layers := by
  constructor
  · rintro ⟨iso⟩
    have hroot := iso.rootLabelSet_eq
    rw [definition57RerootLabeledMolecule_rootLabelSet,
      Finset.inter_eq_left.mpr hsubset] at hroot
    exact hroot
  · intro hroot
    exact ⟨definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
      M hsingle rootLabels hroot⟩

/-! ## The equation-(5.26) retained restriction -/

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-- Exact root-marker compatibility needed to recover the pre-rerooted
retained restriction from the printed equation-(5.26) retained coordinate. -/
def Definition510Equation526RetainedRerootStable
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) : Prop :=
  Finset.Icc 1 s =
    realization.retained.labels.rootLabelSet
      realization.retained.data.layers

/-- Recoverability of the pre-rerooted retained restriction is equivalent to
the exact retained-root stability predicate. -/
theorem retained_physicalEquivalent_retainedWithExternalRoots_iff
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    PhysicalLabeledMoleculeEquivalent realization.retained
        realization.retainedWithExternalRoots ↔
      realization.Definition510Equation526RetainedRerootStable := by
  exact definition57PhysicalLabeledMoleculeEquivalent_reroot_iff_rootLabelSet
    realization.retained realization.retained_isSingleLayerAt
    (Finset.Icc 1 s) realization.externalRootLabels_subset_retainedLabelSet

/-- A stable retained restriction has an explicit complete
physical-label-preserving isomorphism to its printed rerooted coordinate. -/
def retainedPhysicalIsoRetainedWithExternalRoots
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hstable : realization.Definition510Equation526RetainedRerootStable) :
    PhysicalLabeledMoleculeIso realization.retained
      realization.retainedWithExternalRoots :=
  definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    realization.retained realization.retained_isSingleLayerAt
    (Finset.Icc 1 s) hstable

/-- The printed retained coordinate is always stable under a second rerooting
by the same external interval.  This does not recover the pre-rerooted
restriction unless `Definition510Equation526RetainedRerootStable` holds. -/
def retainedWithExternalRootsPhysicalIsoRerootAgain
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    PhysicalLabeledMoleculeIso realization.retainedWithExternalRoots
      (definition57RerootLabeledMolecule
        realization.retainedWithExternalRoots (Finset.Icc 1 s)) :=
  definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    realization.retainedWithExternalRoots
    realization.retainedWithExternalRoots_isSingleLayerAt
    (Finset.Icc 1 s)
    realization.retainedWithExternalRoots_rootLabelsAreInitialSegment.symm

/-- Under an all-lines-root premise, retained-reroot stability reduces to the
strong additional statement that the retained label set itself is `[1,s]`.
Thus all-lines-root normalization alone is not used as a silent replacement
for the exact stability criterion. -/
theorem retainedRerootStable_iff_labelSet_eq_of_allLinesRoot
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hallRoot : Definition57AllLinesRoot realization.retained) :
    realization.Definition510Equation526RetainedRerootStable ↔
      Finset.Icc 1 s = realization.retained.labels.labelSet := by
  unfold Definition510Equation526RetainedRerootStable
  rw [hallRoot]

end Definition510RetainedDiscardedRestrictionRealization

/-! ## Split-boundary formulation -/

namespace Definition510Equation525526PhysicalSplitBoundary

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-- The exact retained-reroot stability condition attached to a complete
physical equation-(5.26) split boundary. -/
def Definition510Equation526RetainedRerootStable
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) : Prop :=
  boundary.realization.Definition510Equation526RetainedRerootStable

/-- For an explicit split boundary, the raw retained complete-component
restriction is physically recoverable from the printed retained coordinate
if and only if the exact retained-reroot stability condition holds. -/
theorem retained_physicalEquivalent_physicalEquation526Pair_retained_iff
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    PhysicalLabeledMoleculeEquivalent boundary.realization.retained
        boundary.physicalEquation526Pair.retained.1 ↔
      boundary.Definition510Equation526RetainedRerootStable := by
  exact boundary.realization
    |>.retained_physicalEquivalent_retainedWithExternalRoots_iff

/-- A stable split boundary carries an explicit physical isomorphism from
its raw retained restriction to the retained coordinate printed in equation
(5.26). -/
def retainedPhysicalIsoPhysicalEquation526PairRetained
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (hstable : boundary.Definition510Equation526RetainedRerootStable) :
    PhysicalLabeledMoleculeIso boundary.realization.retained
      boundary.physicalEquation526Pair.retained.1 :=
  boundary.realization.retainedPhysicalIsoRetainedWithExternalRoots hstable

end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
