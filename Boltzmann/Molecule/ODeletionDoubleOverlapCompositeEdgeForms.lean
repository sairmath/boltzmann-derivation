import Boltzmann.Molecule.ODeletionDistinctAtomSecondSteps

/-!
# Composite edge forms for parallel double-overlap O-deletion peaks

Definition 3.10 edge-form splicing is associative.  This module
applies that exact algebra to both direct and swapped strand pairings in the
double-forward and double-backward overlap shapes.
-/

namespace Boltzmann.Molecule

noncomputable section

/-- Definition 3.10 edge-form splicing is associative whenever both
parenthesizations are certified. -/
theorem OSpliceEdgeForms.assoc
    {first middle last middleLast leftResult firstMiddle rightResult :
      EdgeForm}
    (middle_last : OSpliceEdgeForms middle last middleLast)
    (first_middleLast : OSpliceEdgeForms first middleLast leftResult)
    (first_middle : OSpliceEdgeForms first middle firstMiddle)
    (firstMiddle_last : OSpliceEdgeForms firstMiddle last rightResult) :
    leftResult = rightResult := by
  cases middle_last <;> cases first_middleLast <;>
    cases first_middle <;> cases firstMiddle_last <;> rfl

private inductive ODeletionBranch where
  | first
  | second

private def ODeletionSite.strandAtBranch
    {M : RawIncidence} (site : ODeletionSite M) :
    ODeletionBranch → OStrandAt M site.atom
  | .first => site.first
  | .second => site.second

private def ODeletion.replacementAtBranch
    {source target : MoleculeData}
    (deletion : ODeletion source target) :
    ODeletionBranch → target.incidence.Edge
  | .first => deletion.firstReplacement
  | .second => deletion.secondReplacement

private theorem ODeletion.edgeMap_branch_lower
    {source target : MoleculeData}
    (deletion : ODeletion source target) (branch : ODeletionBranch) :
    deletion.edgeMap
        (deletion.site.strandAtBranch branch).lower =
      deletion.replacementAtBranch branch := by
  cases branch with
  | first => exact deletion.edgeMap_first_lower
  | second => exact deletion.edgeMap_second_lower

private theorem ODeletion.edgeMap_branch_upper
    {source target : MoleculeData}
    (deletion : ODeletion source target) (branch : ODeletionBranch) :
    deletion.edgeMap
        (deletion.site.strandAtBranch branch).upper =
      deletion.replacementAtBranch branch := by
  cases branch with
  | first => exact deletion.edgeMap_first_upper
  | second => exact deletion.edgeMap_second_upper

private theorem ODeletion.replacementFormAtBranch
    {source target : MoleculeData}
    (deletion : ODeletion source target) (branch : ODeletionBranch) :
    OSpliceEdgeForms
      (source.incidence.edgeForm
        (deletion.site.strandAtBranch branch).lower)
      (source.incidence.edgeForm
        (deletion.site.strandAtBranch branch).upper)
      (target.incidence.edgeForm
        (deletion.replacementAtBranch branch)) := by
  cases branch with
  | first => exact deletion.firstReplacementForm
  | second => exact deletion.secondReplacementForm

private theorem ODeletionSite.mapOfDistinctAtomDeletion_branch_lower
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (site : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ site.atom)
    (branch : ODeletionBranch) :
    ((site.mapOfDistinctAtomDeletion deletion hatoms).strandAtBranch
      branch).lower =
      deletion.edgeMap (site.strandAtBranch branch).lower := by
  cases branch <;> rfl

private theorem ODeletionSite.mapOfDistinctAtomDeletion_branch_upper
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (site : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ site.atom)
    (branch : ODeletionBranch) :
    ((site.mapOfDistinctAtomDeletion deletion hatoms).strandAtBranch
      branch).upper =
      deletion.edgeMap (site.strandAtBranch branch).upper := by
  cases branch <;> rfl

/-- Exchange the two orders stored in a distinct-atom second-step
certificate. -/
private noncomputable def ODeletionDistinctAtomSecondSteps.swap
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    ODeletionDistinctAtomSecondSteps
      source secondSite firstSite hatoms.symm where
  firstStep := steps.secondStep
  secondStep := steps.firstStep
  secondSiteAfterFirst := steps.firstSiteAfterSecond
  firstSiteAfterSecond := steps.secondSiteAfterFirst
  secondSiteAfterFirst_eq := by
    simpa only using steps.firstSiteAfterSecond_eq
  firstSiteAfterSecond_eq := by
    simpa only using steps.secondSiteAfterFirst_eq
  deleteSecond := steps.deleteFirst
  deleteFirst := steps.deleteSecond

/-- One aligned strand of a double-forward peak has order-independent final
edge form. -/
private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_forwardBranch
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (firstBranch secondBranch : ODeletionBranch)
    (pair : (firstSite.strandAtBranch firstBranch).lower =
      (secondSite.strandAtBranch secondBranch).upper)
    (secondLower_not_first :
      (secondSite.strandAtBranch secondBranch).lower ∉
        firstSite.removedEdges)
    (firstUpper_not_second :
      (firstSite.strandAtBranch firstBranch).upper ∉
        secondSite.removedEdges)
    (edge : source.incidence.Edge)
    (edge_mem_chain :
      edge = (firstSite.strandAtBranch firstBranch).lower ∨
      edge = (firstSite.strandAtBranch firstBranch).upper ∨
      edge = (secondSite.strandAtBranch secondBranch).lower ∨
      edge = (secondSite.strandAtBranch secondBranch).upper) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have firstLowerForm :=
    steps.firstStep.deletion.survivingEdgeForm_map
      ⟨(secondSite.strandAtBranch secondBranch).lower, by
        simpa only [steps.firstStep.deletion_site] using
          secondLower_not_first⟩
  have secondUpperForm :=
    steps.secondStep.deletion.survivingEdgeForm_map
      ⟨(firstSite.strandAtBranch firstBranch).upper, by
        simpa only [steps.secondStep.deletion_site] using
          firstUpper_not_second⟩
  have firstMapLower :=
    steps.firstStep.deletion.edgeMap_branch_lower firstBranch
  rw [steps.firstStep.deletion_site] at firstMapLower
  have firstSharedMap :
      steps.firstStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).upper =
        steps.firstStep.deletion.replacementAtBranch firstBranch := by
    exact (congrArg steps.firstStep.deletion.edgeMap pair.symm).trans
      firstMapLower
  have secondMapUpper :=
    steps.secondStep.deletion.edgeMap_branch_upper secondBranch
  rw [steps.secondStep.deletion_site] at secondMapUpper
  have secondSharedMap :
      steps.secondStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).lower =
        steps.secondStep.deletion.replacementAtBranch secondBranch := by
    exact (congrArg steps.secondStep.deletion.edgeMap pair).trans
      secondMapUpper
  have middleLast :=
    steps.firstStep.deletion.replacementFormAtBranch firstBranch
  rw [steps.firstStep.deletion_site, pair] at middleLast
  have secondAfterFirstLower :
      (steps.deleteSecond.deletion.site.strandAtBranch
        secondBranch).lower =
        steps.firstStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).lower := by
    calc
      (steps.deleteSecond.deletion.site.strandAtBranch
          secondBranch).lower =
          (steps.secondSiteAfterFirst.strandAtBranch
            secondBranch).lower :=
        congrArg (fun site => (site.strandAtBranch secondBranch).lower)
          steps.deleteSecond.deletion_site
      _ = ((secondSite.mapOfDistinctAtomDeletion
          steps.firstStep.deletion (by
            simpa only [steps.firstStep.deletion_site] using hatoms)
          ).strandAtBranch secondBranch).lower :=
        congrArg (fun site => (site.strandAtBranch secondBranch).lower)
          steps.secondSiteAfterFirst_eq
      _ = steps.firstStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).lower :=
        secondSite.mapOfDistinctAtomDeletion_branch_lower
          steps.firstStep.deletion _ secondBranch
  have secondAfterFirstUpper :
      (steps.deleteSecond.deletion.site.strandAtBranch
        secondBranch).upper =
        steps.firstStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).upper := by
    calc
      (steps.deleteSecond.deletion.site.strandAtBranch
          secondBranch).upper =
          (steps.secondSiteAfterFirst.strandAtBranch
            secondBranch).upper :=
        congrArg (fun site => (site.strandAtBranch secondBranch).upper)
          steps.deleteSecond.deletion_site
      _ = ((secondSite.mapOfDistinctAtomDeletion
          steps.firstStep.deletion (by
            simpa only [steps.firstStep.deletion_site] using hatoms)
          ).strandAtBranch secondBranch).upper :=
        congrArg (fun site => (site.strandAtBranch secondBranch).upper)
          steps.secondSiteAfterFirst_eq
      _ = steps.firstStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).upper :=
        secondSite.mapOfDistinctAtomDeletion_branch_upper
          steps.firstStep.deletion _ secondBranch
  have firstMiddleLast :=
    steps.deleteSecond.deletion.replacementFormAtBranch secondBranch
  rw [secondAfterFirstLower, secondAfterFirstUpper,
    firstLowerForm, firstSharedMap] at firstMiddleLast
  have firstMiddle :=
    steps.secondStep.deletion.replacementFormAtBranch secondBranch
  rw [steps.secondStep.deletion_site] at firstMiddle
  have firstAfterSecondLower :
      (steps.deleteFirst.deletion.site.strandAtBranch
        firstBranch).lower =
        steps.secondStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).lower := by
    calc
      (steps.deleteFirst.deletion.site.strandAtBranch firstBranch).lower =
          (steps.firstSiteAfterSecond.strandAtBranch firstBranch).lower :=
        congrArg (fun site => (site.strandAtBranch firstBranch).lower)
          steps.deleteFirst.deletion_site
      _ = ((firstSite.mapOfDistinctAtomDeletion
          steps.secondStep.deletion (by
            simpa only [steps.secondStep.deletion_site] using hatoms.symm)
          ).strandAtBranch firstBranch).lower :=
        congrArg (fun site => (site.strandAtBranch firstBranch).lower)
          steps.firstSiteAfterSecond_eq
      _ = steps.secondStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).lower :=
        firstSite.mapOfDistinctAtomDeletion_branch_lower
          steps.secondStep.deletion _ firstBranch
  have firstAfterSecondUpper :
      (steps.deleteFirst.deletion.site.strandAtBranch
        firstBranch).upper =
        steps.secondStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).upper := by
    calc
      (steps.deleteFirst.deletion.site.strandAtBranch firstBranch).upper =
          (steps.firstSiteAfterSecond.strandAtBranch firstBranch).upper :=
        congrArg (fun site => (site.strandAtBranch firstBranch).upper)
          steps.deleteFirst.deletion_site
      _ = ((firstSite.mapOfDistinctAtomDeletion
          steps.secondStep.deletion (by
            simpa only [steps.secondStep.deletion_site] using hatoms.symm)
          ).strandAtBranch firstBranch).upper :=
        congrArg (fun site => (site.strandAtBranch firstBranch).upper)
          steps.firstSiteAfterSecond_eq
      _ = steps.secondStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).upper :=
        firstSite.mapOfDistinctAtomDeletion_branch_upper
          steps.secondStep.deletion _ firstBranch
  have firstMiddleLastRight :=
    steps.deleteFirst.deletion.replacementFormAtBranch firstBranch
  rw [firstAfterSecondLower, firstAfterSecondUpper,
    secondSharedMap, secondUpperForm] at firstMiddleLastRight
  have replacementFormEq :=
    middleLast.assoc firstMiddleLast firstMiddle firstMiddleLastRight
  have leftMap :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap
            (secondSite.strandAtBranch secondBranch).lower) =
        steps.deleteSecond.deletion.replacementAtBranch secondBranch := by
    calc
      _ = steps.deleteSecond.deletion.edgeMap
          (steps.deleteSecond.deletion.site.strandAtBranch
            secondBranch).lower :=
        congrArg steps.deleteSecond.deletion.edgeMap
          secondAfterFirstLower.symm
      _ = _ := steps.deleteSecond.deletion.edgeMap_branch_lower secondBranch
  have secondMapLower :=
    steps.secondStep.deletion.edgeMap_branch_lower secondBranch
  rw [steps.secondStep.deletion_site] at secondMapLower
  have secondChain :
      steps.secondStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).lower =
        steps.secondStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).lower := by
    exact secondMapLower.trans
      (secondMapUpper.symm.trans
        (congrArg steps.secondStep.deletion.edgeMap pair.symm))
  have secondSiteChain :
      steps.secondStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).lower =
        steps.secondStep.deletion.edgeMap
          (secondSite.strandAtBranch secondBranch).upper :=
    secondMapLower.trans secondMapUpper.symm
  have rightMap :
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap
            (secondSite.strandAtBranch secondBranch).lower) =
        steps.deleteFirst.deletion.replacementAtBranch firstBranch := by
    rw [secondChain]
    calc
      _ = steps.deleteFirst.deletion.edgeMap
          (steps.deleteFirst.deletion.site.strandAtBranch
            firstBranch).lower :=
        congrArg steps.deleteFirst.deletion.edgeMap
          firstAfterSecondLower.symm
      _ = _ := steps.deleteFirst.deletion.edgeMap_branch_lower firstBranch
  have representativeFormEq :
      steps.deleteSecond.target.incidence.edgeForm
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap
              (secondSite.strandAtBranch secondBranch).lower)) =
        steps.deleteFirst.target.incidence.edgeForm
          (steps.deleteFirst.deletion.edgeMap
            (steps.secondStep.deletion.edgeMap
              (secondSite.strandAtBranch secondBranch).lower)) := by
    rw [leftMap, rightMap]
    exact replacementFormEq
  have firstMapUpper :=
    steps.firstStep.deletion.edgeMap_branch_upper firstBranch
  rw [steps.firstStep.deletion_site] at firstMapUpper
  have firstChain :
      steps.firstStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).lower =
        steps.firstStep.deletion.edgeMap
          (firstSite.strandAtBranch firstBranch).upper :=
    firstMapLower.trans firstMapUpper.symm
  have leftSecondLowerMap :=
    steps.deleteSecond.deletion.edgeMap_branch_lower secondBranch
  have leftSecondUpperMap :=
    steps.deleteSecond.deletion.edgeMap_branch_upper secondBranch
  have leftOuterChain :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap
            (secondSite.strandAtBranch secondBranch).lower) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap
            (secondSite.strandAtBranch secondBranch).upper) := by
    calc
      _ = steps.deleteSecond.deletion.edgeMap
          (steps.deleteSecond.deletion.site.strandAtBranch
            secondBranch).lower :=
        congrArg steps.deleteSecond.deletion.edgeMap
          secondAfterFirstLower.symm
      _ = steps.deleteSecond.deletion.replacementAtBranch secondBranch :=
        leftSecondLowerMap
      _ = steps.deleteSecond.deletion.edgeMap
          (steps.deleteSecond.deletion.site.strandAtBranch
            secondBranch).upper := leftSecondUpperMap.symm
      _ = _ := congrArg steps.deleteSecond.deletion.edgeMap
        secondAfterFirstUpper
  have rightFirstLowerMap :=
    steps.deleteFirst.deletion.edgeMap_branch_lower firstBranch
  have rightFirstUpperMap :=
    steps.deleteFirst.deletion.edgeMap_branch_upper firstBranch
  have rightOuterChain :
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap
            (firstSite.strandAtBranch firstBranch).lower) =
        steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap
            (firstSite.strandAtBranch firstBranch).upper) := by
    calc
      _ = steps.deleteFirst.deletion.edgeMap
          (steps.deleteFirst.deletion.site.strandAtBranch
            firstBranch).lower :=
        congrArg steps.deleteFirst.deletion.edgeMap
          firstAfterSecondLower.symm
      _ = steps.deleteFirst.deletion.replacementAtBranch firstBranch :=
        rightFirstLowerMap
      _ = steps.deleteFirst.deletion.edgeMap
          (steps.deleteFirst.deletion.site.strandAtBranch
            firstBranch).upper := rightFirstUpperMap.symm
      _ = _ := congrArg steps.deleteFirst.deletion.edgeMap
        firstAfterSecondUpper
  have leftEdgeToRepresentative :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap
            (secondSite.strandAtBranch secondBranch).lower) := by
    rcases edge_mem_chain with rfl | rfl | rfl | rfl
    · rw [pair]
      exact leftOuterChain.symm
    · calc
        _ = steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap
              (firstSite.strandAtBranch firstBranch).lower) :=
          congrArg steps.deleteSecond.deletion.edgeMap firstChain.symm
        _ = steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap
              (secondSite.strandAtBranch secondBranch).upper) := by
          rw [pair]
        _ = _ := leftOuterChain.symm
    · rfl
    · exact leftOuterChain.symm
  have rightEdgeToRepresentative :
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge) =
        steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap
            (secondSite.strandAtBranch secondBranch).lower) := by
    rcases edge_mem_chain with rfl | rfl | rfl | rfl
    · rw [pair]
      exact congrArg steps.deleteFirst.deletion.edgeMap
        secondSiteChain.symm
    · calc
        _ = steps.deleteFirst.deletion.edgeMap
            (steps.secondStep.deletion.edgeMap
              (firstSite.strandAtBranch firstBranch).lower) :=
          rightOuterChain.symm
        _ = _ := by
          rw [pair]
          exact congrArg steps.deleteFirst.deletion.edgeMap
            secondSiteChain.symm
    · rfl
    · exact congrArg steps.deleteFirst.deletion.edgeMap
        secondSiteChain.symm
  exact
    calc
      _ = steps.deleteSecond.target.incidence.edgeForm
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap
              (secondSite.strandAtBranch secondBranch).lower)) :=
        congrArg steps.deleteSecond.target.incidence.edgeForm
          leftEdgeToRepresentative
      _ = steps.deleteFirst.target.incidence.edgeForm
          (steps.deleteFirst.deletion.edgeMap
            (steps.secondStep.deletion.edgeMap
              (secondSite.strandAtBranch secondBranch).lower)) :=
        representativeFormEq
      _ = _ := congrArg steps.deleteFirst.target.incidence.edgeForm
        rightEdgeToRepresentative.symm

/-- An edge outside both sites keeps its source form in both deletion
orders. -/
private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_of_not_mem
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (edge : source.incidence.Edge)
    (edge_not_first : edge ∉ firstSite.removedEdges)
    (edge_not_second : edge ∉ secondSite.removedEdges) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have edge_not_firstDeletion :
      edge ∉ steps.firstStep.deletion.site.removedEdges := by
    simpa only [steps.firstStep.deletion_site] using edge_not_first
  have edge_not_secondDeletion :
      edge ∉ steps.secondStep.deletion.site.removedEdges := by
    simpa only [steps.secondStep.deletion_site] using edge_not_second
  have firstForm := steps.firstStep.deletion.survivingEdgeForm_map
    ⟨edge, edge_not_firstDeletion⟩
  have secondForm := steps.secondStep.deletion.survivingEdgeForm_map
    ⟨edge, edge_not_secondDeletion⟩
  have leftRemovedEq :
      steps.deleteSecond.deletion.site.removedEdges =
        secondSite.removedEdges.image steps.firstStep.deletion.edgeMap := by
    calc
      steps.deleteSecond.deletion.site.removedEdges =
          steps.secondSiteAfterFirst.removedEdges :=
        congrArg ODeletionSite.removedEdges
          steps.deleteSecond.deletion_site
      _ = (secondSite.mapOfDistinctAtomDeletion
          steps.firstStep.deletion (by
            simpa only [steps.firstStep.deletion_site] using hatoms)
          ).removedEdges :=
        congrArg ODeletionSite.removedEdges
          steps.secondSiteAfterFirst_eq
      _ = secondSite.removedEdges.image
          steps.firstStep.deletion.edgeMap :=
        secondSite.removedEdges_mapOfDistinctAtomDeletion
          steps.firstStep.deletion _
  have mapped_not_left :
      steps.firstStep.deletion.edgeMap edge ∉
        steps.deleteSecond.deletion.site.removedEdges := by
    intro mappedMem
    rw [leftRemovedEq] at mappedMem
    rcases Finset.mem_image.mp mappedMem with
      ⟨otherEdge, otherMem, mapsEq⟩
    have sourceEq : edge = otherEdge :=
      steps.firstStep.deletion.edgeMap_eq_of_retained_left
        edge_not_firstDeletion mapsEq.symm
    exact edge_not_second (sourceEq ▸ otherMem)
  have leftForm := steps.deleteSecond.deletion.survivingEdgeForm_map
    ⟨steps.firstStep.deletion.edgeMap edge, mapped_not_left⟩
  have rightRemovedEq :
      steps.deleteFirst.deletion.site.removedEdges =
        firstSite.removedEdges.image steps.secondStep.deletion.edgeMap := by
    calc
      steps.deleteFirst.deletion.site.removedEdges =
          steps.firstSiteAfterSecond.removedEdges :=
        congrArg ODeletionSite.removedEdges
          steps.deleteFirst.deletion_site
      _ = (firstSite.mapOfDistinctAtomDeletion
          steps.secondStep.deletion (by
            simpa only [steps.secondStep.deletion_site] using hatoms.symm)
          ).removedEdges :=
        congrArg ODeletionSite.removedEdges
          steps.firstSiteAfterSecond_eq
      _ = firstSite.removedEdges.image
          steps.secondStep.deletion.edgeMap :=
        firstSite.removedEdges_mapOfDistinctAtomDeletion
          steps.secondStep.deletion _
  have mapped_not_right :
      steps.secondStep.deletion.edgeMap edge ∉
        steps.deleteFirst.deletion.site.removedEdges := by
    intro mappedMem
    rw [rightRemovedEq] at mappedMem
    rcases Finset.mem_image.mp mappedMem with
      ⟨otherEdge, otherMem, mapsEq⟩
    have sourceEq : edge = otherEdge :=
      steps.secondStep.deletion.edgeMap_eq_of_retained_left
        edge_not_secondDeletion mapsEq.symm
    exact edge_not_first (sourceEq ▸ otherMem)
  have rightForm := steps.deleteFirst.deletion.survivingEdgeForm_map
    ⟨steps.secondStep.deletion.edgeMap edge, mapped_not_right⟩
  exact leftForm.trans (firstForm.trans (secondForm.symm.trans rightForm.symm))

/-- Every source edge has the same final form in the directly paired
double-forward order. -/
private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_doubleForward_direct
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (intersectionFirst :
      firstSite.removedEdges ∩ secondSite.removedEdges =
        {firstSite.first.lower, firstSite.second.lower})
    (firstPair : firstSite.first.lower = secondSite.first.upper)
    (secondPair : firstSite.second.lower = secondSite.second.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have secondFirstLower_not_first :
      secondSite.first.lower ∉ firstSite.removedEdges := by
    intro lowerMem
    have intersectionMem : secondSite.first.lower ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨lowerMem, secondSite.first_lower_mem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact secondSite.first_lower_ne_first_upper
        (firstEq.trans firstPair)
    · exact secondSite.first_lower_ne_second_upper
        (secondEq.trans secondPair)
  have secondSecondLower_not_first :
      secondSite.second.lower ∉ firstSite.removedEdges := by
    intro lowerMem
    have intersectionMem : secondSite.second.lower ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨lowerMem, secondSite.second_lower_mem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact secondSite.first_upper_ne_second_lower
        (firstEq.trans firstPair).symm
    · exact secondSite.second_lower_ne_second_upper
        (secondEq.trans secondPair)
  have firstFirstUpper_not_second :
      firstSite.first.upper ∉ secondSite.removedEdges := by
    intro upperMem
    have intersectionMem : firstSite.first.upper ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨firstSite.first_upper_mem, upperMem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact firstSite.first_lower_ne_first_upper firstEq.symm
    · exact firstSite.first_upper_ne_second_lower secondEq
  have firstSecondUpper_not_second :
      firstSite.second.upper ∉ secondSite.removedEdges := by
    intro upperMem
    have intersectionMem : firstSite.second.upper ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨firstSite.second_upper_mem, upperMem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact firstSite.first_lower_ne_second_upper firstEq.symm
    · exact firstSite.second_lower_ne_second_upper secondEq.symm
  by_cases edgeFirst : edge ∈ firstSite.removedEdges
  · rw [firstSite.mem_removedEdges_iff edge] at edgeFirst
    rcases edgeFirst with rfl | rfl | rfl | rfl
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .first .first firstPair secondFirstLower_not_first
          firstFirstUpper_not_second _ (Or.inl rfl)
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .first .first firstPair secondFirstLower_not_first
          firstFirstUpper_not_second _ (Or.inr (Or.inl rfl))
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .second .second secondPair secondSecondLower_not_first
          firstSecondUpper_not_second _ (Or.inl rfl)
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .second .second secondPair secondSecondLower_not_first
          firstSecondUpper_not_second _ (Or.inr (Or.inl rfl))
  · by_cases edgeSecond : edge ∈ secondSite.removedEdges
    · rw [secondSite.mem_removedEdges_iff edge] at edgeSecond
      rcases edgeSecond with rfl | rfl | rfl | rfl
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .first .first firstPair secondFirstLower_not_first
            firstFirstUpper_not_second _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .first .first firstPair secondFirstLower_not_first
            firstFirstUpper_not_second _ (Or.inr (Or.inr (Or.inr rfl)))
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .second .second secondPair secondSecondLower_not_first
            firstSecondUpper_not_second _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .second .second secondPair secondSecondLower_not_first
            firstSecondUpper_not_second _ (Or.inr (Or.inr (Or.inr rfl)))
    · exact steps.compositeEdgeForm_eq_of_not_mem
        edge edgeFirst edgeSecond

/-- Every source edge has the same final form in the swapped-strand
double-forward order. -/
private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_doubleForward_swapped
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (intersectionFirst :
      firstSite.removedEdges ∩ secondSite.removedEdges =
        {firstSite.first.lower, firstSite.second.lower})
    (firstPair : firstSite.first.lower = secondSite.second.upper)
    (secondPair : firstSite.second.lower = secondSite.first.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have secondFirstLower_not_first :
      secondSite.first.lower ∉ firstSite.removedEdges := by
    intro lowerMem
    have intersectionMem : secondSite.first.lower ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨lowerMem, secondSite.first_lower_mem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact secondSite.first_lower_ne_second_upper
        (firstEq.trans firstPair)
    · exact secondSite.first_lower_ne_first_upper
        (secondEq.trans secondPair)
  have secondSecondLower_not_first :
      secondSite.second.lower ∉ firstSite.removedEdges := by
    intro lowerMem
    have intersectionMem : secondSite.second.lower ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨lowerMem, secondSite.second_lower_mem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact secondSite.second_lower_ne_second_upper
        (firstEq.trans firstPair)
    · exact secondSite.first_upper_ne_second_lower
        (secondEq.trans secondPair).symm
  have firstFirstUpper_not_second :
      firstSite.first.upper ∉ secondSite.removedEdges := by
    intro upperMem
    have intersectionMem : firstSite.first.upper ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨firstSite.first_upper_mem, upperMem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact firstSite.first_lower_ne_first_upper firstEq.symm
    · exact firstSite.first_upper_ne_second_lower secondEq
  have firstSecondUpper_not_second :
      firstSite.second.upper ∉ secondSite.removedEdges := by
    intro upperMem
    have intersectionMem : firstSite.second.upper ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨firstSite.second_upper_mem, upperMem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact firstSite.first_lower_ne_second_upper firstEq.symm
    · exact firstSite.second_lower_ne_second_upper secondEq.symm
  by_cases edgeFirst : edge ∈ firstSite.removedEdges
  · rw [firstSite.mem_removedEdges_iff edge] at edgeFirst
    rcases edgeFirst with rfl | rfl | rfl | rfl
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .first .second firstPair secondSecondLower_not_first
          firstFirstUpper_not_second _ (Or.inl rfl)
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .first .second firstPair secondSecondLower_not_first
          firstFirstUpper_not_second _ (Or.inr (Or.inl rfl))
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .second .first secondPair secondFirstLower_not_first
          firstSecondUpper_not_second _ (Or.inl rfl)
    · exact steps.compositeEdgeForm_eq_forwardBranch
        .second .first secondPair secondFirstLower_not_first
          firstSecondUpper_not_second _ (Or.inr (Or.inl rfl))
  · by_cases edgeSecond : edge ∈ secondSite.removedEdges
    · rw [secondSite.mem_removedEdges_iff edge] at edgeSecond
      rcases edgeSecond with rfl | rfl | rfl | rfl
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .second .first secondPair secondFirstLower_not_first
            firstSecondUpper_not_second _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .second .first secondPair secondFirstLower_not_first
            firstSecondUpper_not_second _ (Or.inr (Or.inr (Or.inr rfl)))
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .first .second firstPair secondSecondLower_not_first
            firstFirstUpper_not_second _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact steps.compositeEdgeForm_eq_forwardBranch
          .first .second firstPair secondSecondLower_not_first
            firstFirstUpper_not_second _ (Or.inr (Or.inr (Or.inr rfl)))
    · exact steps.compositeEdgeForm_eq_of_not_mem
        edge edgeFirst edgeSecond

/-- Direct first-strand form coherence for the double-forward critical
pair. -/
private theorem ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_doubleForward_direct_first
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (intersectionFirst :
      firstSite.removedEdges ∩ secondSite.removedEdges =
        {firstSite.first.lower, firstSite.second.lower})
    (firstPair : firstSite.first.lower = secondSite.first.upper)
    (secondPair : firstSite.second.lower = secondSite.second.upper) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap secondSite.first.lower)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap secondSite.first.lower)) := by
  have secondFirstLower_not_first :
      secondSite.first.lower ∉ firstSite.removedEdges := by
    intro lowerMem
    have intersectionMem : secondSite.first.lower ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨lowerMem, secondSite.first_lower_mem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact secondSite.first_lower_ne_first_upper
        (firstEq.trans firstPair)
    · exact secondSite.first_lower_ne_second_upper
        (secondEq.trans secondPair)
  have firstFirstUpper_not_second :
      firstSite.first.upper ∉ secondSite.removedEdges := by
    intro upperMem
    have intersectionMem : firstSite.first.upper ∈
        firstSite.removedEdges ∩ secondSite.removedEdges :=
      Finset.mem_inter.mpr ⟨firstSite.first_upper_mem, upperMem⟩
    rw [intersectionFirst] at intersectionMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at intersectionMem
    rcases intersectionMem with firstEq | secondEq
    · exact firstSite.first_lower_ne_first_upper firstEq.symm
    · exact firstSite.first_upper_ne_second_lower secondEq
  have firstLowerForm :=
    steps.firstStep.deletion.survivingEdgeForm_map
      ⟨secondSite.first.lower, by
        simpa only [steps.firstStep.deletion_site] using
          secondFirstLower_not_first⟩
  have secondUpperForm :=
    steps.secondStep.deletion.survivingEdgeForm_map
      ⟨firstSite.first.upper, by
        simpa only [steps.secondStep.deletion_site] using
          firstFirstUpper_not_second⟩
  have firstSharedMap :
      steps.firstStep.deletion.edgeMap secondSite.first.upper =
        steps.firstStep.deletion.firstReplacement := by
    have mapFirstLower := steps.firstStep.deletion.edgeMap_first_lower
    rw [steps.firstStep.deletion_site] at mapFirstLower
    calc
      steps.firstStep.deletion.edgeMap secondSite.first.upper =
          steps.firstStep.deletion.edgeMap firstSite.first.lower :=
        congrArg steps.firstStep.deletion.edgeMap firstPair.symm
      _ = steps.firstStep.deletion.firstReplacement := mapFirstLower
  have secondSharedMap :
      steps.secondStep.deletion.edgeMap firstSite.first.lower =
        steps.secondStep.deletion.firstReplacement := by
    have mapFirstUpper := steps.secondStep.deletion.edgeMap_first_upper
    rw [steps.secondStep.deletion_site] at mapFirstUpper
    calc
      steps.secondStep.deletion.edgeMap firstSite.first.lower =
          steps.secondStep.deletion.edgeMap secondSite.first.upper :=
        congrArg steps.secondStep.deletion.edgeMap firstPair
      _ = steps.secondStep.deletion.firstReplacement := mapFirstUpper
  have middleLast := steps.firstStep.deletion.firstReplacementForm
  rw [steps.firstStep.deletion_site, firstPair] at middleLast
  have secondAfterFirstLower :
      steps.deleteSecond.deletion.site.first.lower =
        steps.firstStep.deletion.edgeMap secondSite.first.lower := by
    calc
      steps.deleteSecond.deletion.site.first.lower =
          steps.secondSiteAfterFirst.first.lower :=
        congrArg (fun site => site.first.lower)
          steps.deleteSecond.deletion_site
      _ = (secondSite.mapOfDistinctAtomDeletion
          steps.firstStep.deletion (by
            simpa only [steps.firstStep.deletion_site] using hatoms)).first.lower :=
        congrArg (fun site => site.first.lower)
          steps.secondSiteAfterFirst_eq
      _ = steps.firstStep.deletion.edgeMap secondSite.first.lower :=
        ODeletionSite.mapOfDistinctAtomDeletion_first_lower
          steps.firstStep.deletion secondSite _
  have secondAfterFirstUpper :
      steps.deleteSecond.deletion.site.first.upper =
        steps.firstStep.deletion.edgeMap secondSite.first.upper := by
    calc
      steps.deleteSecond.deletion.site.first.upper =
          steps.secondSiteAfterFirst.first.upper :=
        congrArg (fun site => site.first.upper)
          steps.deleteSecond.deletion_site
      _ = (secondSite.mapOfDistinctAtomDeletion
          steps.firstStep.deletion (by
            simpa only [steps.firstStep.deletion_site] using hatoms)).first.upper :=
        congrArg (fun site => site.first.upper)
          steps.secondSiteAfterFirst_eq
      _ = steps.firstStep.deletion.edgeMap secondSite.first.upper :=
        ODeletionSite.mapOfDistinctAtomDeletion_first_upper
          steps.firstStep.deletion secondSite _
  have firstMiddleLast := steps.deleteSecond.deletion.firstReplacementForm
  rw [secondAfterFirstLower, secondAfterFirstUpper,
    firstLowerForm, firstSharedMap] at firstMiddleLast
  have firstMiddle := steps.secondStep.deletion.firstReplacementForm
  rw [steps.secondStep.deletion_site] at firstMiddle
  have firstAfterSecondLower :
      steps.deleteFirst.deletion.site.first.lower =
        steps.secondStep.deletion.edgeMap firstSite.first.lower := by
    calc
      steps.deleteFirst.deletion.site.first.lower =
          steps.firstSiteAfterSecond.first.lower :=
        congrArg (fun site => site.first.lower)
          steps.deleteFirst.deletion_site
      _ = (firstSite.mapOfDistinctAtomDeletion
          steps.secondStep.deletion (by
            simpa only [steps.secondStep.deletion_site] using hatoms.symm)).first.lower :=
        congrArg (fun site => site.first.lower)
          steps.firstSiteAfterSecond_eq
      _ = steps.secondStep.deletion.edgeMap firstSite.first.lower :=
        ODeletionSite.mapOfDistinctAtomDeletion_first_lower
          steps.secondStep.deletion firstSite _
  have firstAfterSecondUpper :
      steps.deleteFirst.deletion.site.first.upper =
        steps.secondStep.deletion.edgeMap firstSite.first.upper := by
    calc
      steps.deleteFirst.deletion.site.first.upper =
          steps.firstSiteAfterSecond.first.upper :=
        congrArg (fun site => site.first.upper)
          steps.deleteFirst.deletion_site
      _ = (firstSite.mapOfDistinctAtomDeletion
          steps.secondStep.deletion (by
            simpa only [steps.secondStep.deletion_site] using hatoms.symm)).first.upper :=
        congrArg (fun site => site.first.upper)
          steps.firstSiteAfterSecond_eq
      _ = steps.secondStep.deletion.edgeMap firstSite.first.upper :=
        ODeletionSite.mapOfDistinctAtomDeletion_first_upper
          steps.secondStep.deletion firstSite _
  have firstMiddleLastRight :=
    steps.deleteFirst.deletion.firstReplacementForm
  rw [firstAfterSecondLower, firstAfterSecondUpper,
    secondSharedMap, secondUpperForm] at firstMiddleLastRight
  have replacementFormEq :
      steps.deleteSecond.target.incidence.edgeForm
          steps.deleteSecond.deletion.firstReplacement =
        steps.deleteFirst.target.incidence.edgeForm
          steps.deleteFirst.deletion.firstReplacement :=
    middleLast.assoc firstMiddleLast firstMiddle firstMiddleLastRight
  have leftMap :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap secondSite.first.lower) =
        steps.deleteSecond.deletion.firstReplacement := by
    calc
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap secondSite.first.lower) =
          steps.deleteSecond.deletion.edgeMap
            steps.deleteSecond.deletion.site.first.lower :=
        congrArg steps.deleteSecond.deletion.edgeMap
          secondAfterFirstLower.symm
      _ = steps.deleteSecond.deletion.firstReplacement :=
        steps.deleteSecond.deletion.edgeMap_first_lower
  have secondChain :
      steps.secondStep.deletion.edgeMap secondSite.first.lower =
        steps.secondStep.deletion.edgeMap firstSite.first.lower := by
    have mapFirstLower := steps.secondStep.deletion.edgeMap_first_lower
    rw [steps.secondStep.deletion_site] at mapFirstLower
    have mapFirstUpper := steps.secondStep.deletion.edgeMap_first_upper
    rw [steps.secondStep.deletion_site] at mapFirstUpper
    calc
      steps.secondStep.deletion.edgeMap secondSite.first.lower =
          steps.secondStep.deletion.firstReplacement := mapFirstLower
      _ = steps.secondStep.deletion.edgeMap secondSite.first.upper :=
        mapFirstUpper.symm
      _ = steps.secondStep.deletion.edgeMap firstSite.first.lower :=
        congrArg steps.secondStep.deletion.edgeMap firstPair.symm
  have rightMap :
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap secondSite.first.lower) =
        steps.deleteFirst.deletion.firstReplacement := by
    rw [secondChain]
    calc
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap firstSite.first.lower) =
          steps.deleteFirst.deletion.edgeMap
            steps.deleteFirst.deletion.site.first.lower :=
        congrArg steps.deleteFirst.deletion.edgeMap
          firstAfterSecondLower.symm
      _ = steps.deleteFirst.deletion.firstReplacement :=
        steps.deleteFirst.deletion.edgeMap_first_lower
  rw [leftMap, rightMap]
  exact replacementFormEq

/-- Complete edge-form order-independence for the double-forward overlap,
including direct and swapped strand pairing and every Definition 3.10 splice
form. -/
theorem ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_doubleForward
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (intersectionFirst :
      firstSite.removedEdges ∩ secondSite.removedEdges =
        {firstSite.first.lower, firstSite.second.lower})
    (strandPairing :
      (firstSite.first.lower = secondSite.first.upper ∧
          firstSite.second.lower = secondSite.second.upper) ∨
        (firstSite.first.lower = secondSite.second.upper ∧
          firstSite.second.lower = secondSite.first.upper))
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  rcases strandPairing with direct | swapped
  · exact steps.compositeEdgeForm_eq_doubleForward_direct
      intersectionFirst direct.1 direct.2 edge
  · exact steps.compositeEdgeForm_eq_doubleForward_swapped
      intersectionFirst swapped.1 swapped.2 edge

/-- Complete edge-form order-independence for the double-backward overlap.
It is the double-forward theorem for the exchanged deletion order. -/
theorem ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_doubleBackward
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (intersectionSecond :
      firstSite.removedEdges ∩ secondSite.removedEdges =
        {secondSite.first.lower, secondSite.second.lower})
    (strandPairing :
      (firstSite.first.upper = secondSite.first.lower ∧
          firstSite.second.upper = secondSite.second.lower) ∨
        (firstSite.first.upper = secondSite.second.lower ∧
          firstSite.second.upper = secondSite.first.lower))
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  let swappedSteps := steps.swap
  have swappedIntersection :
      secondSite.removedEdges ∩ firstSite.removedEdges =
        {secondSite.first.lower, secondSite.second.lower} := by
    rw [Finset.inter_comm]
    exact intersectionSecond
  rcases strandPairing with direct | swapped
  · have formEq := swappedSteps.compositeEdgeForm_eq_doubleForward_direct
        swappedIntersection direct.1.symm direct.2.symm edge
    simpa only [swappedSteps,
      ODeletionDistinctAtomSecondSteps.swap] using formEq.symm
  · have formEq := swappedSteps.compositeEdgeForm_eq_doubleForward_swapped
        swappedIntersection swapped.2.symm swapped.1.symm edge
    simpa only [swappedSteps,
      ODeletionDistinctAtomSecondSteps.swap] using formEq.symm

end

end Boltzmann.Molecule
