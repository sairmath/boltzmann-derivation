module

public import Boltzmann.HardSphere.RootedPenroseComponentExtraction
public import Boltzmann.HardSphere.SingleLayerRerooting

/-!
# External-root realization for the retained Penrose molecule

The retained whole-component restriction constructed in the proof of
Proposition 5.10 has the correct incidence and physical labels, but its
transported finish-layer data need not declare precisely `[1,s]` to be roots.
This file applies the explicit rerooting operation to the supplied standalone
retained molecule and proves the root clauses of Definition 5.7 exactly.

The construction is conditional only on the existing retained/discarded
restriction realization.  It does not assert that such a realization or a
creation trace exists.  Deleted-cluster bounds and the forest condition are
handled separately by the component-restriction graph transport layer.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-! ## Component ownership of restricted particle lines -/

/-- The generic selected-component equivalence sends the standalone
component of a mapped retained line to the source component of that line.
The proof uses the exact transported bottom end, so it also covers an
atom-free one-edge line. -/
@[simp]
theorem componentEquivSelectedSource_moleculeComponentOfLine_map
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components)
    (line : ComponentRestrictionLine source
      restriction.sourceWellFormed.lineEndWellFormed components) :
    (componentEquivSelectedSource restriction
      (standalone.incidence.moleculeComponentOfLine
        restriction.targetWellFormed.lineEndWellFormed
        (restriction.lineEquiv line))).1 =
      source.incidence.moleculeComponentOfLine
        restriction.sourceWellFormed.lineEndWellFormed line.1 := by
  unfold RawIncidence.moleculeComponentOfLine
  rw [restriction.bottomEndOf_map,
    componentEquivSelectedSource_moleculeComponentOfEdge,
    restriction.bottomEndEquiv_edge]
  simp
  rfl

/-! ## Every external root label occurs in the retained restriction -/

/-- The transported target line carrying any label in `[1,s]` lies in a
retained component. -/
theorem targetExternalRootLine_mem_targetRetainedLines
    (root : Definition510Root s) :
    trace.targetExternalRootLine s_le_N root ∈
      trace.targetRetainedLines s_le_N := by
  rw [trace.mem_targetRetainedLines_iff,
    trace.mem_targetRetainedComponents_iff]
  refine ⟨root, ?_⟩
  rw [trace.targetComponentEquiv_componentOf_targetExternalRootLine]
  rw [((definition510RootedTruncatedPenroseData base s_le_N).graphAt F.1)
    |>.mem_componentVertices_iff]

/-- The exact external interval `[1,s]` is contained in the physical label
set of every supplied standalone retained restriction. -/
theorem externalRootLabels_subset_retainedLabelSet
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Finset.Icc 1 s ⊆ realization.retained.labels.labelSet := by
  intro label hlabel
  let root : Definition510Root s := ⟨label, hlabel⟩
  apply (realization.mem_retainedLabelSet_iff label).mpr
  refine ⟨trace.targetExternalRootLine s_le_N root,
    targetExternalRootLine_mem_targetRetainedLines
      (trace := trace) root, ?_⟩
  exact trace.targetExternalRootLine_label s_le_N root

/-! ## The retained molecule rerooted by `[1,s]` -/

/-- The standalone retained molecule with exactly the externally selected
physical labels `[1,s]` declared to be intrinsic roots. -/
def retainedWithExternalRoots
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    LabeledMolecule :=
  definition57RerootLabeledMolecule realization.retained
    (Finset.Icc 1 s)

@[simp]
theorem retainedWithExternalRoots_data_incidence
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    (realization.retainedWithExternalRoots).data.incidence =
      realization.retained.data.incidence :=
  rfl

@[simp]
theorem retainedWithExternalRoots_labels_apply
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (line : realization.retained.data.incidence.Line) :
    realization.retainedWithExternalRoots.labels line =
      realization.retained.labels line :=
  rfl

/-- The retained restriction remains in the fixed physical layer of the
creation trace. -/
theorem retained_isSingleLayerAt
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Definition57IsSingleLayerAt ell realization.retained := by
  rcases trace.target_isSingleLayerAt with ⟨hlow, hhigh⟩
  constructor
  · rw [← realization.retainedRestriction.bounds_eq]
    exact hlow
  · rw [← realization.retainedRestriction.bounds_eq]
    exact hhigh

/-- Rerooting does not alter the one-layer interval. -/
theorem retainedWithExternalRoots_isSingleLayerAt
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Definition57IsSingleLayerAt ell
      realization.retainedWithExternalRoots :=
  (definition57RerootLabeledMolecule_isSingleLayerAt_iff
    realization.retained (Finset.Icc 1 s) ell).mpr
      realization.retained_isSingleLayerAt

/-- The intrinsic root-label set of the rerooted retained molecule is
literally `[1,s]`. -/
theorem retainedWithExternalRoots_rootLabelsAreInitialSegment
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Definition57RootLabelsAreInitialSegment s
      realization.retainedWithExternalRoots :=
  definition57RerootLabeledMolecule_rootLabelsAreInitialSegment
    realization.retained s
      realization.externalRootLabels_subset_retainedLabelSet

/-- Every complete component of the rerooted retained molecule contains an
intrinsic root.  The root is obtained from the concrete external `[1,s]`
label in the corresponding retained target component and is not inferred
from the target molecule's old finish-layer data. -/
theorem retainedWithExternalRoots_everyComponentContainsRoot
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (component :
      Definition57ExactComponent realization.retainedWithExternalRoots) :
    Definition57ExactComponentContainsRoot
      realization.retainedWithExternalRoots component := by
  let retainedComponent : Definition57ExactComponent realization.retained :=
    component
  change Definition57ExactComponentContainsRoot
    realization.retainedWithExternalRoots retainedComponent
  have hexternal :=
    realization.retainedComponent_hasExternalPhysicalRootLabel
      retainedComponent
  rcases hexternal with ⟨targetLine, htargetOwner, _hretainedLabel,
    hexternalLabel⟩
  have htargetLine : targetLine ∈
      target.data.linesInMoleculeComponents
        target.wellFormed.lineEndWellFormed
        (trace.targetRetainedComponents s_le_N) := by
    rw [mem_retainedRestrictionLineCarrier_iff (trace := trace),
      trace.mem_targetRetainedLines_iff, htargetOwner]
    exact (realization.retainedComponentEquivTargetRetainedComponent
      retainedComponent).2
  let sourceLine : ComponentRestrictionLine target.data
      target.wellFormed.lineEndWellFormed
      (trace.targetRetainedComponents s_le_N) :=
    ⟨targetLine, htargetLine⟩
  let retainedLine : realization.retained.data.incidence.Line :=
    realization.retainedRestriction.lineEquiv sourceLine
  apply (definition57RerootLabeledMolecule_componentContainsRoot_iff
    realization.retained (Finset.Icc 1 s) retainedComponent).mpr
  refine ⟨retainedLine, ?_, ?_⟩
  · rw [show realization.retained.labels retainedLine =
        target.labels targetLine by
      exact realization.retainedLabel_map sourceLine]
    exact hexternalLabel
  · apply realization.retainedComponentEquivTargetRetainedComponent.injective
    apply Subtype.ext
    change
      (componentEquivSelectedSource realization.retainedRestriction
        (realization.retained.data.incidence.moleculeComponentOfLine
          realization.retained.wellFormed.lineEndWellFormed
          retainedLine)).1 =
        (componentEquivSelectedSource realization.retainedRestriction
          retainedComponent).1
    dsimp [retainedLine]
    rw [componentEquivSelectedSource_moleculeComponentOfLine_map]
    exact htargetOwner

/-- The four Definition-5.7 clauses that involve only layer positivity,
single-layer structure, the exact root-label set, and root coverage of every
component.  Cluster bounds and forestness are intentionally not bundled into
this theorem. -/
theorem retainedWithExternalRoots_rootAndLayerConditions
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    1 ≤ ell ∧
      Definition57IsSingleLayerAt ell
        realization.retainedWithExternalRoots ∧
      Definition57RootLabelsAreInitialSegment s
        realization.retainedWithExternalRoots ∧
      ∀ component : Definition57ExactComponent
          realization.retainedWithExternalRoots,
        Definition57ExactComponentContainsRoot
          realization.retainedWithExternalRoots component := by
  exact ⟨base.1.layer_positive,
    realization.retainedWithExternalRoots_isSingleLayerAt,
    realization.retainedWithExternalRoots_rootLabelsAreInitialSegment,
    realization.retainedWithExternalRoots_everyComponentContainsRoot⟩

end Definition510RetainedDiscardedRestrictionRealization

end

end Boltzmann.HardSphere
