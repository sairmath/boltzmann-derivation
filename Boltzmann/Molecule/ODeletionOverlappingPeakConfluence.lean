module

public import Boltzmann.Molecule.ODeletionCanonicalConsequences
public import Boltzmann.Molecule.ODeletionDoubleOverlapCompositeEdgeForms
public import Boltzmann.Molecule.ODeletionSingleOverlapCompositeEdgeForms

/-!
# Confluence for overlapping distinct-atom O-deletion peaks

The four classified overlap shapes satisfy the exact composite edge-form
coherence required by the generic final-target isomorphism.  Given deletion
certificates remain the two literal peak legs; only their transported second
steps are chosen canonically.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- All four classified overlap shapes satisfy the exact final-coherence
boundary. -/
theorem ODeletionSite.OverlapShape.finalCoherence
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (shape : ODeletionSite.OverlapShape firstSite secondSite)
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    ODeletionDistinctAtomFinalCoherence steps :=
  ODeletionDistinctAtomFinalCoherence.of_compositeEdgeForm_eq steps (by
    intro edge
    cases shape with
    | singleForward shared intersection_eq parentVia
        firstPosition secondPosition =>
        exact steps.compositeEdgeForm_eq_singleForward
          shared intersection_eq parentVia
          firstPosition secondPosition edge
    | singleBackward shared intersection_eq parentVia
        firstPosition secondPosition =>
        exact steps.compositeEdgeForm_eq_singleBackward
          shared intersection_eq parentVia
          firstPosition secondPosition edge
    | doubleForward intersection_eq_first _ strandPairing =>
        exact steps.compositeEdgeForm_eq_doubleForward
          intersection_eq_first strandPairing edge
    | doubleBackward _ intersection_eq_second strandPairing =>
        exact steps.compositeEdgeForm_eq_doubleBackward
          intersection_eq_second strandPairing edge)

/-- Retain two given deletion certificates as the legs of a distinct-atom
peak and construct only the two canonical deletions at their transported
residual sites. -/
noncomputable def canonicalODeletionDistinctAtomSecondStepsOfDeletions
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (hatoms : first.site.atom ≠ second.site.atom) :
    ODeletionDistinctAtomSecondSteps
      source first.site second.site hatoms := by
  let firstStep : ODeletionAtSiteResult source first.site := {
    target := firstTarget
    deletion := first
    deletion_site := rfl
  }
  let secondStep : ODeletionAtSiteResult source second.site := {
    target := secondTarget
    deletion := second
    deletion_site := rfl
  }
  let secondSiteAfterFirst :=
    second.site.mapOfDistinctAtomDeletion first hatoms
  let firstSiteAfterSecond :=
    first.site.mapOfDistinctAtomDeletion second hatoms.symm
  have secondAfterFirstAdmissible :
      secondSiteAfterFirst.SpliceAdmissible :=
    second.site.spliceAdmissible_mapOfDistinctAtomDeletion first hatoms
      second.site_spliceAdmissible
  have firstAfterSecondAdmissible :
      firstSiteAfterSecond.SpliceAdmissible :=
    first.site.spliceAdmissible_mapOfDistinctAtomDeletion second hatoms.symm
      first.site_spliceAdmissible
  let deleteSecond := canonicalODeletionAtSiteResult
    firstTarget secondSiteAfterFirst first.targetWellFormed
      secondAfterFirstAdmissible
  let deleteFirst := canonicalODeletionAtSiteResult
    secondTarget firstSiteAfterSecond second.targetWellFormed
      firstAfterSecondAdmissible
  exact {
    firstStep := firstStep
    secondStep := secondStep
    secondSiteAfterFirst := secondSiteAfterFirst
    firstSiteAfterSecond := firstSiteAfterSecond
    secondSiteAfterFirst_eq := rfl
    firstSiteAfterSecond_eq := rfl
    deleteSecond := deleteSecond
    deleteFirst := deleteFirst
  }

/-- Explicit terminal completion of the left final target closes any
classified distinct-atom overlap peak with certified second steps. -/
theorem ODeletionSite.OverlapShape.lineCoherentTerminalDiamond
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (shape : ODeletionSite.OverlapShape firstSite secondSite)
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (completion : Nonempty
      (AllODeletedCMolecule steps.deleteSecond.target)) :
    Nonempty (ODeletionLineCoherentTerminalDiamondWitness
      steps.firstStep.deletion steps.secondStep.deletion) := by
  rcases completion with ⟨result⟩
  exact ⟨ODeletionLineCoherentTerminalDiamondWitness.of_distinct_atom_second_steps
      steps
      (shape.finalCoherence steps) result.deletion⟩

/-- Every overlapping distinct-atom peak from a full source has a
line-coherent terminal diamond.  The two given deletions remain the peak legs;
only their residual second steps are chosen canonically. -/
theorem oDeletionLineCoherentTerminalDiamond_of_full_overlapping_distinct_atoms
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (sourceFull : source.IsFull)
    (hatoms : first.site.atom ≠ second.site.atom)
    (overlap : ¬ Disjoint
      first.site.removedEdges second.site.removedEdges) :
    Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second) := by
  have overlapNonempty :
      (first.site.removedEdges ∩ second.site.removedEdges).Nonempty := by
    by_contra notNonempty
    apply overlap
    rw [Finset.disjoint_left]
    intro edge firstMem secondMem
    exact notNonempty
      ⟨edge, Finset.mem_inter.mpr ⟨firstMem, secondMem⟩⟩
  let shape := ODeletionSite.overlapShape_of_nonempty
    first.sourceWellFormed.linePathWellFormed
    first.sourceWellFormed.parentAcyclic
    first.site second.site hatoms overlapNonempty
  let steps := canonicalODeletionDistinctAtomSecondStepsOfDeletions
    first second hatoms
  have leftTargetFull : steps.deleteSecond.target.IsFull :=
    steps.deleteSecond.deletion.target_isFull
      (steps.firstStep.deletion.target_isFull sourceFull)
  exact shape.lineCoherentTerminalDiamond steps
    (allODeletedCMolecule_nonempty_full steps.deleteSecond.target
      steps.deleteSecond.target_wellFormed leftTargetFull)

/-- The four overlap-form theorems close the full-source local
line-coherent terminal-diamond criterion. -/
theorem oDeletionFullSourceLineCoherentTerminalDiamondCriterion_of_overlap_shapes :
    ODeletionFullSourceLineCoherentTerminalDiamondCriterion :=
  oDeletionFullSourceLineCoherentTerminalDiamondCriterion_of_overlapping_distinct_atoms
    (fun first second sourceFull hatoms overlap ↦
      oDeletionLineCoherentTerminalDiamond_of_full_overlapping_distinct_atoms
        first second sourceFull hatoms overlap)

/-- The four overlap-form theorems imply exact all-O normal-form coherence
for full sources. -/
theorem fullSourceAllODeletionIsoNormalFormCriterion_of_overlap_shapes :
    FullSourceAllODeletionIsoNormalFormCriterion :=
  fullSourceAllODeletionIsoNormalFormCriterion_of_overlapping_distinct_atoms
    (fun first second sourceFull hatoms overlap ↦
      oDeletionLineCoherentTerminalDiamond_of_full_overlapping_distinct_atoms
        first second sourceFull hatoms overlap)

end

end Boltzmann.Molecule
