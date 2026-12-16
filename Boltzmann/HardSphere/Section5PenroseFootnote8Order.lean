module

public import Boltzmann.Molecule.FullLineConnectionComponents
public import Boltzmann.Molecule.ComponentRestrictionComponentLineReader
public import Boltzmann.HardSphere.RootedPenroseRetainedRerooting
public import Boltzmann.HardSphere.Section5PenroseRelabelOrder

/-!
# Footnote 8 on the actual retained molecule supplies the Penrose graph order

The source is the ORIGINAL retained molecule obtained by the existing
creation trace and complete-component restriction, including its external
root markers. The supplied relabeling is precisely the original Footnote-8
structure. A primitive physical-label square identifies its particle action
with the ambient permutation; no graph-order conclusion is assumed.

The proof lifts a base line in a rooted F-component through the actual
creation and restriction line equivalences. Component ownership and physical
labels commute with both maps. The original equality-or-full-bond-connection
relation, including empty lines, supplies the Footnote-8 premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1} {created : LabeledMolecule}
  (trace : Definition510CreationTrace base F.1 schedule created)
  (realization : Definition510RetainedDiscardedRestrictionRealization F trace)

private theorem createdLine_retained (root : Definition510Root s)
    (line : base.1.data.incidence.Line)
    (member : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed line ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F.1 root) :
    trace.chain.lineToStartEquiv.symm line ∈ created.data.linesInMoleculeComponents
      created.wellFormed.lineEndWellFormed (trace.targetRetainedComponents s_le_N) := by
  rw [Definition510RetainedDiscardedRestrictionRealization.mem_retainedRestrictionLineCarrier_iff,
    trace.mem_targetRetainedLines_iff, trace.mem_targetRetainedComponents_iff]
  refine ⟨root, ?_⟩
  rw [trace.targetComponentEquivRootedGraphComponent_componentOfLine,
    trace.chain.lineToStartEquiv.apply_symm_apply]
  rw [FiniteUndirectedMultigraph.mem_componentVertices_iff,
    FiniteUndirectedMultigraph.componentOf_eq_iff]
  exact ((definition510RootedTruncatedPenroseData base s_le_N).mem_rootComponentVertices_iff
    F.1 root _).mp member

private def retainedLine (root : Definition510Root s) (line : base.1.data.incidence.Line)
    (member : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed line ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F.1 root) :
    realization.retainedWithExternalRoots.data.incidence.Line :=
  realization.retainedRestriction.lineEquiv
    ⟨trace.chain.lineToStartEquiv.symm line, createdLine_retained trace root line member⟩

private theorem retainedLine_label (root : Definition510Root s) (line : base.1.data.incidence.Line)
    (member : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed line ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F.1 root) :
    realization.retainedWithExternalRoots.labels (retainedLine trace realization root line member) =
      definition510BaseLineLabeling base line := by
  change realization.retained.labels (realization.retainedRestriction.lineEquiv _) = _
  rw [realization.retainedLabel_map, trace.chain.label_lineToStartEquiv,
    trace.chain.lineToStartEquiv.apply_symm_apply]
  rfl

private theorem retainedLine_component_eq (root : Definition510Root s)
    (first second : base.1.data.incidence.Line)
    (firstMem : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed first ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F.1 root)
    (secondMem : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed second ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F.1 root) :
    realization.retainedWithExternalRoots.data.incidence.moleculeComponentOfLine
        realization.retainedWithExternalRoots.wellFormed.lineEndWellFormed
        (retainedLine trace realization root first firstMem) =
      realization.retainedWithExternalRoots.data.incidence.moleculeComponentOfLine
        realization.retainedWithExternalRoots.wellFormed.lineEndWellFormed
        (retainedLine trace realization root second secondMem) := by
  change realization.retained.data.incidence.moleculeComponentOfLine
      realization.retained.wellFormed.lineEndWellFormed
      (realization.retainedRestriction.lineEquiv
        ⟨trace.chain.lineToStartEquiv.symm first, createdLine_retained trace root first firstMem⟩) =
    realization.retained.data.incidence.moleculeComponentOfLine
      realization.retained.wellFormed.lineEndWellFormed
      (realization.retainedRestriction.lineEquiv
        ⟨trace.chain.lineToStartEquiv.symm second, createdLine_retained trace root second secondMem⟩)
  apply realization.retainedRestriction.moleculeComponentEquivSelectedSource.injective
  apply Subtype.ext
  rw [realization.retainedRestriction.moleculeComponentEquivSelectedSource_moleculeComponentOfLine,
    realization.retainedRestriction.moleculeComponentEquivSelectedSource_moleculeComponentOfLine]
  simp only [Equiv.symm_apply_apply]
  change definition57ExactComponentOfLine created (trace.chain.lineToStartEquiv.symm first) =
    definition57ExactComponentOfLine created (trace.chain.lineToStartEquiv.symm second)
  apply (trace.targetComponentEquivRootedGraphComponent s_le_N).injective
  rw [trace.targetComponentEquivRootedGraphComponent_componentOfLine,
    trace.targetComponentEquivRootedGraphComponent_componentOfLine,
    trace.chain.lineToStartEquiv.apply_symm_apply, trace.chain.lineToStartEquiv.apply_symm_apply]
  rw [FiniteUndirectedMultigraph.componentOf_eq_iff]
  have firstRoot := ((definition510RootedTruncatedPenroseData base s_le_N).mem_rootComponentVertices_iff
    F.1 root _).mp firstMem
  have secondRoot := ((definition510RootedTruncatedPenroseData base s_le_N).mem_rootComponentVertices_iff
    F.1 root _).mp secondMem
  exact Relation.EqvGen.trans _ _ _ firstRoot.symm secondRoot

/-- The actual retained-molecule Footnote-8 condition supplies the exact
rooted-graph label-order premise. Only the physical label commuting square
identifies the ambient permutation; arbitrary molecule presentations and
all retained empty lines remain in the theorem. -/
theorem definition510RootedComponentLabelOrderPreserving_of_retainedRelabeling
    {renamed : LabeledMolecule} (sigma : Equiv.Perm ℕ)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      realization.retainedWithExternalRoots renamed)
    (labels : ∀ line, renamed.labels (relabeling.dataIso.incidenceIso.lineEquiv line) =
      sigma (realization.retainedWithExternalRoots.labels line)) :
    Definition510RootedComponentLabelOrderPreserving (sigma := sigma) base s_le_N F.1 := by
  intro root first second firstMem secondMem less
  let retainedFirst := retainedLine trace realization root first firstMem
  let retainedSecond := retainedLine trace realization root second secondMem
  have connected : Definition57LinesInSameComponent realization.retainedWithExternalRoots.data
      retainedSecond retainedFirst :=
    realization.retainedWithExternalRoots.data.incidence
      |>.eq_or_linesConnectedVia_atomFinset_of_componentOfLine_eq
        realization.retainedWithExternalRoots.wellFormed.linePathWellFormed
        realization.retainedWithExternalRoots.wellFormed.atomsHaveTwoTopPorts
        realization.retainedWithExternalRoots.wellFormed.atomsHaveTwoBottomPorts
        (retainedLine_component_eq trace realization root second first secondMem firstMem)
  have sourceLess : realization.retainedWithExternalRoots.labels retainedFirst <
      realization.retainedWithExternalRoots.labels retainedSecond := by
    simpa only [retainedFirst, retainedSecond, retainedLine_label] using less
  have transported := relabeling.order_within_component retainedSecond retainedFirst connected sourceLess
  rw [labels, labels] at transported
  simpa only [retainedFirst, retainedSecond, retainedLine_label] using transported

end

end Boltzmann.HardSphere
