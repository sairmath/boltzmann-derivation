module

public import Boltzmann.Molecule.ODeletionDistinctAtomFinalTargetIso

/-!
# Composite edge forms for singleton-overlap O-deletion peaks

For the forward and backward singleton overlap shapes from the critical-pair
classification, this module proves that both deletion orders assign the same
edge form to every source-edge quotient fiber.  The proofs use the canonical
distinct-atom second steps and their common composite edge-map kernel.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private theorem OSpliceEdgeForms.singleForward_outer_contraction
    {outerFirst outerSecond firstResult secondResult leftResult rightResult :
      EdgeForm}
    (deleteFirst : OSpliceEdgeForms .bond outerFirst firstResult)
    (deleteSecond : OSpliceEdgeForms outerSecond .bond secondResult)
    (deleteSecondAfterFirst :
      OSpliceEdgeForms outerSecond firstResult leftResult)
    (deleteFirstAfterSecond :
      OSpliceEdgeForms secondResult outerFirst rightResult) :
    leftResult = rightResult := by
  cases deleteFirst <;> cases deleteSecond <;>
    exact deleteSecondAfterFirst.result_unique deleteFirstAfterSecond

private theorem ODeletion.lowerSharedSpliceData
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (site : ODeletionSite source.incidence)
    (site_eq : deletion.site = site)
    (shared : source.incidence.Edge)
    (position :
      shared = site.first.lower ∨ shared = site.second.lower) :
    ∃ outer : source.incidence.Edge,
      ((shared = site.first.lower ∧ outer = site.first.upper) ∨
        (shared = site.second.lower ∧ outer = site.second.upper)) ∧
      outer ≠ shared ∧
      OSpliceEdgeForms
        (source.incidence.edgeForm shared)
        (source.incidence.edgeForm outer)
        (target.incidence.edgeForm (deletion.edgeMap shared)) := by
  have firstLowerEq : deletion.site.first.lower = site.first.lower :=
    congrArg (fun s : ODeletionSite source.incidence => s.first.lower) site_eq
  have firstUpperEq : deletion.site.first.upper = site.first.upper :=
    congrArg (fun s : ODeletionSite source.incidence => s.first.upper) site_eq
  have secondLowerEq : deletion.site.second.lower = site.second.lower :=
    congrArg (fun s : ODeletionSite source.incidence => s.second.lower) site_eq
  have secondUpperEq : deletion.site.second.upper = site.second.upper :=
    congrArg (fun s : ODeletionSite source.incidence => s.second.upper) site_eq
  rcases position with position | position
  · refine ⟨site.first.upper, Or.inl ⟨position, rfl⟩, ?_, ?_⟩
    · simpa only [position] using site.first_lower_ne_first_upper.symm
    have splice := deletion.firstReplacementForm
    rw [firstLowerEq, firstUpperEq] at splice
    have mapShared : deletion.edgeMap shared = deletion.firstReplacement := by
      calc
        deletion.edgeMap shared = deletion.edgeMap site.first.lower :=
          congrArg deletion.edgeMap position
        _ = deletion.edgeMap deletion.site.first.lower :=
          congrArg deletion.edgeMap firstLowerEq.symm
        _ = deletion.firstReplacement := deletion.edgeMap_first_lower
    rw [mapShared]
    simpa only [position] using splice
  · refine ⟨site.second.upper, Or.inr ⟨position, rfl⟩, ?_, ?_⟩
    · simpa only [position] using site.second_lower_ne_second_upper.symm
    have splice := deletion.secondReplacementForm
    rw [secondLowerEq, secondUpperEq] at splice
    have mapShared : deletion.edgeMap shared = deletion.secondReplacement := by
      calc
        deletion.edgeMap shared = deletion.edgeMap site.second.lower :=
          congrArg deletion.edgeMap position
        _ = deletion.edgeMap deletion.site.second.lower :=
          congrArg deletion.edgeMap secondLowerEq.symm
        _ = deletion.secondReplacement := deletion.edgeMap_second_lower
    rw [mapShared]
    simpa only [position] using splice

private theorem ODeletion.upperSharedSpliceData
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (site : ODeletionSite source.incidence)
    (site_eq : deletion.site = site)
    (shared : source.incidence.Edge)
    (position :
      shared = site.first.upper ∨ shared = site.second.upper) :
    ∃ outer : source.incidence.Edge,
      ((shared = site.first.upper ∧ outer = site.first.lower) ∨
        (shared = site.second.upper ∧ outer = site.second.lower)) ∧
      outer ≠ shared ∧
      OSpliceEdgeForms
        (source.incidence.edgeForm outer)
        (source.incidence.edgeForm shared)
        (target.incidence.edgeForm (deletion.edgeMap shared)) := by
  have firstLowerEq : deletion.site.first.lower = site.first.lower :=
    congrArg (fun s : ODeletionSite source.incidence => s.first.lower) site_eq
  have firstUpperEq : deletion.site.first.upper = site.first.upper :=
    congrArg (fun s : ODeletionSite source.incidence => s.first.upper) site_eq
  have secondLowerEq : deletion.site.second.lower = site.second.lower :=
    congrArg (fun s : ODeletionSite source.incidence => s.second.lower) site_eq
  have secondUpperEq : deletion.site.second.upper = site.second.upper :=
    congrArg (fun s : ODeletionSite source.incidence => s.second.upper) site_eq
  rcases position with position | position
  · refine ⟨site.first.lower, Or.inl ⟨position, rfl⟩, ?_, ?_⟩
    · simpa only [position] using site.first_lower_ne_first_upper
    have splice := deletion.firstReplacementForm
    rw [firstLowerEq, firstUpperEq] at splice
    have mapShared : deletion.edgeMap shared = deletion.firstReplacement := by
      calc
        deletion.edgeMap shared = deletion.edgeMap site.first.upper :=
          congrArg deletion.edgeMap position
        _ = deletion.edgeMap deletion.site.first.upper :=
          congrArg deletion.edgeMap firstUpperEq.symm
        _ = deletion.firstReplacement := deletion.edgeMap_first_upper
    rw [mapShared]
    simpa only [position] using splice
  · refine ⟨site.second.lower, Or.inr ⟨position, rfl⟩, ?_, ?_⟩
    · simpa only [position] using site.second_lower_ne_second_upper
    have splice := deletion.secondReplacementForm
    rw [secondLowerEq, secondUpperEq] at splice
    have mapShared : deletion.edgeMap shared = deletion.secondReplacement := by
      calc
        deletion.edgeMap shared = deletion.edgeMap site.second.upper :=
          congrArg deletion.edgeMap position
        _ = deletion.edgeMap deletion.site.second.upper :=
          congrArg deletion.edgeMap secondUpperEq.symm
        _ = deletion.secondReplacement := deletion.edgeMap_second_upper
    rw [mapShared]
    simpa only [position] using splice

private theorem mappedUpperSharedSpliceData
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDistinctAtomDeletion deletion hatoms)
    (shared outer : source.incidence.Edge)
    (pairing :
      (shared = other.first.upper ∧ outer = other.first.lower) ∨
        (shared = other.second.upper ∧ outer = other.second.lower)) :
    OSpliceEdgeForms
      (middle.incidence.edgeForm (deletion.edgeMap outer))
      (middle.incidence.edgeForm (deletion.edgeMap shared))
      (target.incidence.edgeForm
        (next.edgeMap (deletion.edgeMap shared))) := by
  rcases pairing with ⟨sharedEq, outerEq⟩ | ⟨sharedEq, outerEq⟩
  · have lowerEq : next.site.first.lower =
        deletion.edgeMap other.first.lower := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_first_lower]
    have upperEq : next.site.first.upper =
        deletion.edgeMap other.first.upper := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_first_upper]
    have splice := next.firstReplacementForm
    rw [lowerEq, upperEq]
      at splice
    have mapShared : next.edgeMap (deletion.edgeMap shared) =
        next.firstReplacement := by
      calc
        next.edgeMap (deletion.edgeMap shared) =
            next.edgeMap (deletion.edgeMap other.first.upper) :=
          congrArg (fun edge => next.edgeMap (deletion.edgeMap edge)) sharedEq
        _ = next.edgeMap next.site.first.upper :=
          congrArg next.edgeMap upperEq.symm
        _ = next.firstReplacement := next.edgeMap_first_upper
    rw [mapShared, outerEq, sharedEq]
    exact splice
  · have lowerEq : next.site.second.lower =
        deletion.edgeMap other.second.lower := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_second_lower]
    have upperEq : next.site.second.upper =
        deletion.edgeMap other.second.upper := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_second_upper]
    have splice := next.secondReplacementForm
    rw [lowerEq, upperEq] at splice
    have mapShared : next.edgeMap (deletion.edgeMap shared) =
        next.secondReplacement := by
      calc
        next.edgeMap (deletion.edgeMap shared) =
            next.edgeMap (deletion.edgeMap other.second.upper) :=
          congrArg (fun edge => next.edgeMap (deletion.edgeMap edge)) sharedEq
        _ = next.edgeMap next.site.second.upper :=
          congrArg next.edgeMap upperEq.symm
        _ = next.secondReplacement := next.edgeMap_second_upper
    rw [mapShared, outerEq, sharedEq]
    exact splice

private theorem mappedLowerSharedSpliceData
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDistinctAtomDeletion deletion hatoms)
    (shared outer : source.incidence.Edge)
    (pairing :
      (shared = other.first.lower ∧ outer = other.first.upper) ∨
        (shared = other.second.lower ∧ outer = other.second.upper)) :
    OSpliceEdgeForms
      (middle.incidence.edgeForm (deletion.edgeMap shared))
      (middle.incidence.edgeForm (deletion.edgeMap outer))
      (target.incidence.edgeForm
        (next.edgeMap (deletion.edgeMap shared))) := by
  rcases pairing with ⟨sharedEq, outerEq⟩ | ⟨sharedEq, outerEq⟩
  · have lowerEq : next.site.first.lower =
        deletion.edgeMap other.first.lower := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_first_lower]
    have upperEq : next.site.first.upper =
        deletion.edgeMap other.first.upper := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_first_upper]
    have splice := next.firstReplacementForm
    rw [lowerEq, upperEq] at splice
    have mapShared : next.edgeMap (deletion.edgeMap shared) =
        next.firstReplacement := by
      calc
        next.edgeMap (deletion.edgeMap shared) =
            next.edgeMap (deletion.edgeMap other.first.lower) :=
          congrArg (fun edge => next.edgeMap (deletion.edgeMap edge)) sharedEq
        _ = next.edgeMap next.site.first.lower :=
          congrArg next.edgeMap lowerEq.symm
        _ = next.firstReplacement := next.edgeMap_first_lower
    rw [mapShared, sharedEq, outerEq]
    exact splice
  · have lowerEq : next.site.second.lower =
        deletion.edgeMap other.second.lower := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_second_lower]
    have upperEq : next.site.second.upper =
        deletion.edgeMap other.second.upper := by
      rw [site_eq, ODeletionSite.mapOfDistinctAtomDeletion_second_upper]
    have splice := next.secondReplacementForm
    rw [lowerEq, upperEq] at splice
    have mapShared : next.edgeMap (deletion.edgeMap shared) =
        next.secondReplacement := by
      calc
        next.edgeMap (deletion.edgeMap shared) =
            next.edgeMap (deletion.edgeMap other.second.lower) :=
          congrArg (fun edge => next.edgeMap (deletion.edgeMap edge)) sharedEq
        _ = next.edgeMap next.site.second.lower :=
          congrArg next.edgeMap lowerEq.symm
        _ = next.secondReplacement := next.edgeMap_second_lower
    rw [mapShared, sharedEq, outerEq]
    exact splice

/-- In a forward singleton overlap, the two deletion orders give the same
edge form on the complete three-edge quotient fiber containing the shared
bond. -/
private theorem ODeletionDistinctAtomSecondSteps.compositeSharedEdgeForm_eq_singleForward
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared firstSite.atom secondSite.atom)
    (firstPosition :
      shared = firstSite.first.lower ∨
        shared = firstSite.second.lower)
    (secondPosition :
      shared = secondSite.first.upper ∨
        shared = secondSite.second.upper) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap shared)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap shared)) := by
  rcases steps.firstStep.deletion.lowerSharedSpliceData
      firstSite steps.firstStep.deletion_site shared firstPosition with
    ⟨firstOuter, firstPairing, firstOuter_ne, firstSplice⟩
  rcases steps.secondStep.deletion.upperSharedSpliceData
      secondSite steps.secondStep.deletion_site shared secondPosition with
    ⟨secondOuter, secondPairing, secondOuter_ne, secondSplice⟩
  have firstOuter_not_second :
      firstOuter ∉ secondSite.removedEdges := by
    intro firstOuterMem
    have interMem :
        firstOuter ∈ firstSite.removedEdges ∩ secondSite.removedEdges := by
      apply Finset.mem_inter.mpr
      refine ⟨?_, firstOuterMem⟩
      rcases firstPairing with pairing | pairing
      · rw [pairing.2]
        exact firstSite.first_upper_mem
      · rw [pairing.2]
        exact firstSite.second_upper_mem
    rw [intersection_eq] at interMem
    exact firstOuter_ne (by simpa using interMem)
  have secondOuter_not_first :
      secondOuter ∉ firstSite.removedEdges := by
    intro secondOuterMem
    have interMem :
        secondOuter ∈ firstSite.removedEdges ∩ secondSite.removedEdges := by
      apply Finset.mem_inter.mpr
      refine ⟨secondOuterMem, ?_⟩
      rcases secondPairing with pairing | pairing
      · rw [pairing.2]
        exact secondSite.first_lower_mem
      · rw [pairing.2]
        exact secondSite.second_lower_mem
    rw [intersection_eq] at interMem
    exact secondOuter_ne (by simpa using interMem)
  have firstOuterForm :=
    steps.secondStep.deletion.survivingEdgeForm_map
      ⟨firstOuter, by
        simpa only [steps.secondStep.deletion_site] using
          firstOuter_not_second⟩
  have secondOuterForm :=
    steps.firstStep.deletion.survivingEdgeForm_map
      ⟨secondOuter, by
        simpa only [steps.firstStep.deletion_site] using
          secondOuter_not_first⟩
  have leftSplice := mappedUpperSharedSpliceData
    steps.firstStep.deletion secondSite
      (by simpa only [steps.firstStep.deletion_site] using hatoms)
    steps.deleteSecond.deletion
    (steps.deleteSecond.deletion_site.trans
      steps.secondSiteAfterFirst_eq)
    shared secondOuter secondPairing
  have rightSplice := mappedLowerSharedSpliceData
    steps.secondStep.deletion firstSite
      (by simpa only [steps.secondStep.deletion_site] using hatoms.symm)
    steps.deleteFirst.deletion
    (steps.deleteFirst.deletion_site.trans
      steps.firstSiteAfterSecond_eq)
    shared firstOuter firstPairing
  have sharedBond : source.incidence.edgeForm shared = .bond :=
    parentVia.1
  rw [sharedBond] at firstSplice secondSplice
  rw [secondOuterForm] at leftSplice
  rw [firstOuterForm] at rightSplice
  exact OSpliceEdgeForms.singleForward_outer_contraction
    firstSplice secondSplice leftSplice rightSplice

/-- In a backward singleton overlap, the two deletion orders give the same
edge form on the complete three-edge quotient fiber containing the shared
bond. -/
private theorem ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_remote
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (edge : source.incidence.Edge)
    (notFirst : edge ∉ firstSite.removedEdges)
    (notSecond : edge ∉ secondSite.removedEdges) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have firstRetained : edge ∉ steps.firstStep.deletion.site.removedEdges := by
    simpa only [steps.firstStep.deletion_site] using notFirst
  have secondRetained : edge ∉ steps.secondStep.deletion.site.removedEdges := by
    simpa only [steps.secondStep.deletion_site] using notSecond
  have leftMappedRetained :
      steps.firstStep.deletion.edgeMap edge ∉
        steps.deleteSecond.deletion.site.removedEdges := by
    rw [steps.deleteSecond.deletion_site,
      steps.secondSiteAfterFirst_eq,
      secondSite.removedEdges_mapOfDistinctAtomDeletion]
    intro mappedMem
    rw [Finset.mem_image] at mappedMem
    rcases mappedMem with ⟨otherEdge, otherMem, mapsEq⟩
    have edgeEq : edge = otherEdge :=
      steps.firstStep.deletion.edgeMap_eq_of_retained_left
        firstRetained mapsEq.symm
    exact notSecond (by simpa only [edgeEq] using otherMem)
  have rightMappedRetained :
      steps.secondStep.deletion.edgeMap edge ∉
        steps.deleteFirst.deletion.site.removedEdges := by
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq,
      firstSite.removedEdges_mapOfDistinctAtomDeletion]
    intro mappedMem
    rw [Finset.mem_image] at mappedMem
    rcases mappedMem with ⟨otherEdge, otherMem, mapsEq⟩
    have edgeEq : edge = otherEdge :=
      steps.secondStep.deletion.edgeMap_eq_of_retained_left
        secondRetained mapsEq.symm
    exact notFirst (by simpa only [edgeEq] using otherMem)
  calc
    steps.deleteSecond.target.incidence.edgeForm
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap edge)) =
        steps.firstStep.target.incidence.edgeForm
          (steps.firstStep.deletion.edgeMap edge) :=
      steps.deleteSecond.deletion.survivingEdgeForm_map
        ⟨steps.firstStep.deletion.edgeMap edge, leftMappedRetained⟩
    _ = source.incidence.edgeForm edge :=
      steps.firstStep.deletion.survivingEdgeForm_map
        ⟨edge, firstRetained⟩
    _ = steps.secondStep.target.incidence.edgeForm
          (steps.secondStep.deletion.edgeMap edge) :=
      (steps.secondStep.deletion.survivingEdgeForm_map
        ⟨edge, secondRetained⟩).symm
    _ = steps.deleteFirst.target.incidence.edgeForm
          (steps.deleteFirst.deletion.edgeMap
            (steps.secondStep.deletion.edgeMap edge)) :=
      (steps.deleteFirst.deletion.survivingEdgeForm_map
        ⟨steps.secondStep.deletion.edgeMap edge,
          rightMappedRetained⟩).symm

private def ODeletionDistinctAtomSecondSteps.swap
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

private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_firstFirstIndependent
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (lowerNotSecond : firstSite.first.lower ∉ secondSite.removedEdges)
    (upperNotSecond : firstSite.first.upper ∉ secondSite.removedEdges)
    (edge : source.incidence.Edge)
    (edgePosition :
      edge = firstSite.first.lower ∨ edge = firstSite.first.upper) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have firstMapLower :
      steps.firstStep.deletion.edgeMap firstSite.first.lower =
        steps.firstStep.deletion.firstReplacement := by
    calc
      steps.firstStep.deletion.edgeMap firstSite.first.lower =
          steps.firstStep.deletion.edgeMap
            steps.firstStep.deletion.site.first.lower :=
        congrArg steps.firstStep.deletion.edgeMap
          (congrArg (fun site : ODeletionSite source.incidence =>
            site.first.lower) steps.firstStep.deletion_site).symm
      _ = steps.firstStep.deletion.firstReplacement :=
        steps.firstStep.deletion.edgeMap_first_lower
  have firstMapUpper :
      steps.firstStep.deletion.edgeMap firstSite.first.upper =
        steps.firstStep.deletion.firstReplacement := by
    calc
      steps.firstStep.deletion.edgeMap firstSite.first.upper =
          steps.firstStep.deletion.edgeMap
            steps.firstStep.deletion.site.first.upper :=
        congrArg steps.firstStep.deletion.edgeMap
          (congrArg (fun site : ODeletionSite source.incidence =>
            site.first.upper) steps.firstStep.deletion_site).symm
      _ = steps.firstStep.deletion.firstReplacement :=
        steps.firstStep.deletion.edgeMap_first_upper
  have replacementRetained :
      steps.firstStep.deletion.firstReplacement ∉
        steps.deleteSecond.deletion.site.removedEdges := by
    rw [steps.deleteSecond.deletion_site,
      steps.secondSiteAfterFirst_eq,
      secondSite.removedEdges_mapOfDistinctAtomDeletion]
    intro replacementMem
    rw [Finset.mem_image] at replacementMem
    rcases replacementMem with ⟨otherEdge, otherMem, mapsEq⟩
    have mapsLower :
        steps.firstStep.deletion.edgeMap otherEdge =
          steps.firstStep.deletion.edgeMap firstSite.first.lower :=
      mapsEq.trans firstMapLower.symm
    rcases (steps.firstStep.deletion.edgeMap_eq_iff _ _).mp mapsLower with
      otherEq | sameFirst | sameSecond
    · exact lowerNotSecond (by simpa only [otherEq] using otherMem)
    · rw [steps.firstStep.deletion_site] at sameFirst
      simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at sameFirst
      rcases sameFirst.1 with otherEq | otherEq
      · exact lowerNotSecond (by simpa only [otherEq] using otherMem)
      · exact upperNotSecond (by simpa only [otherEq] using otherMem)
    · rw [steps.firstStep.deletion_site] at sameSecond
      simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at sameSecond
      rcases sameSecond.2 with lowerEq | lowerEq
      · exact firstSite.first_lower_ne_second_lower lowerEq
      · exact firstSite.first_lower_ne_second_upper lowerEq
  have sourceSplice := steps.firstStep.deletion.firstReplacementForm
  rw [steps.firstStep.deletion_site] at sourceSplice
  have lowerRetained :
      firstSite.first.lower ∉ steps.secondStep.deletion.site.removedEdges := by
    simpa only [steps.secondStep.deletion_site] using lowerNotSecond
  have upperRetained :
      firstSite.first.upper ∉ steps.secondStep.deletion.site.removedEdges := by
    simpa only [steps.secondStep.deletion_site] using upperNotSecond
  have lowerForm := steps.secondStep.deletion.survivingEdgeForm_map
    ⟨firstSite.first.lower, lowerRetained⟩
  have upperForm := steps.secondStep.deletion.survivingEdgeForm_map
    ⟨firstSite.first.upper, upperRetained⟩
  have rightSplice := steps.deleteFirst.deletion.firstReplacementForm
  have rightLower : steps.deleteFirst.deletion.site.first.lower =
      steps.secondStep.deletion.edgeMap firstSite.first.lower := by
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq,
      ODeletionSite.mapOfDistinctAtomDeletion_first_lower]
  have rightUpper : steps.deleteFirst.deletion.site.first.upper =
      steps.secondStep.deletion.edgeMap firstSite.first.upper := by
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq,
      ODeletionSite.mapOfDistinctAtomDeletion_first_upper]
  rw [rightLower, rightUpper, lowerForm, upperForm] at rightSplice
  have replacementForms :
      steps.firstStep.target.incidence.edgeForm
          steps.firstStep.deletion.firstReplacement =
        steps.deleteFirst.target.incidence.edgeForm
          steps.deleteFirst.deletion.firstReplacement :=
    sourceSplice.result_unique rightSplice
  have firstMapEdge :
      steps.firstStep.deletion.edgeMap edge =
        steps.firstStep.deletion.firstReplacement := by
    rcases edgePosition with rfl | rfl
    · exact firstMapLower
    · exact firstMapUpper
  have rightMapEdge :
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge) =
        steps.deleteFirst.deletion.firstReplacement := by
    rcases edgePosition with rfl | rfl
    · calc
        steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap firstSite.first.lower) =
            steps.deleteFirst.deletion.edgeMap
              steps.deleteFirst.deletion.site.first.lower :=
          congrArg steps.deleteFirst.deletion.edgeMap rightLower.symm
        _ = steps.deleteFirst.deletion.firstReplacement :=
          steps.deleteFirst.deletion.edgeMap_first_lower
    · calc
        steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap firstSite.first.upper) =
            steps.deleteFirst.deletion.edgeMap
              steps.deleteFirst.deletion.site.first.upper :=
          congrArg steps.deleteFirst.deletion.edgeMap rightUpper.symm
        _ = steps.deleteFirst.deletion.firstReplacement :=
          steps.deleteFirst.deletion.edgeMap_first_upper
  rw [firstMapEdge, rightMapEdge]
  calc
    steps.deleteSecond.target.incidence.edgeForm
          (steps.deleteSecond.deletion.edgeMap
            steps.firstStep.deletion.firstReplacement) =
        steps.firstStep.target.incidence.edgeForm
          steps.firstStep.deletion.firstReplacement :=
      steps.deleteSecond.deletion.survivingEdgeForm_map
        ⟨steps.firstStep.deletion.firstReplacement,
          replacementRetained⟩
    _ = steps.deleteFirst.target.incidence.edgeForm
          steps.deleteFirst.deletion.firstReplacement := replacementForms


private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_firstSecondIndependent
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (lowerNotSecond : firstSite.second.lower ∉ secondSite.removedEdges)
    (upperNotSecond : firstSite.second.upper ∉ secondSite.removedEdges)
    (edge : source.incidence.Edge)
    (edgePosition :
      edge = firstSite.second.lower ∨ edge = firstSite.second.upper) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have firstMapLower :
      steps.firstStep.deletion.edgeMap firstSite.second.lower =
        steps.firstStep.deletion.secondReplacement := by
    calc
      steps.firstStep.deletion.edgeMap firstSite.second.lower =
          steps.firstStep.deletion.edgeMap
            steps.firstStep.deletion.site.second.lower :=
        congrArg steps.firstStep.deletion.edgeMap
          (congrArg (fun site : ODeletionSite source.incidence =>
            site.second.lower) steps.firstStep.deletion_site).symm
      _ = steps.firstStep.deletion.secondReplacement :=
        steps.firstStep.deletion.edgeMap_second_lower
  have firstMapUpper :
      steps.firstStep.deletion.edgeMap firstSite.second.upper =
        steps.firstStep.deletion.secondReplacement := by
    calc
      steps.firstStep.deletion.edgeMap firstSite.second.upper =
          steps.firstStep.deletion.edgeMap
            steps.firstStep.deletion.site.second.upper :=
        congrArg steps.firstStep.deletion.edgeMap
          (congrArg (fun site : ODeletionSite source.incidence =>
            site.second.upper) steps.firstStep.deletion_site).symm
      _ = steps.firstStep.deletion.secondReplacement :=
        steps.firstStep.deletion.edgeMap_second_upper
  have replacementRetained :
      steps.firstStep.deletion.secondReplacement ∉
        steps.deleteSecond.deletion.site.removedEdges := by
    rw [steps.deleteSecond.deletion_site,
      steps.secondSiteAfterFirst_eq,
      secondSite.removedEdges_mapOfDistinctAtomDeletion]
    intro replacementMem
    rw [Finset.mem_image] at replacementMem
    rcases replacementMem with ⟨otherEdge, otherMem, mapsEq⟩
    have mapsLower :
        steps.firstStep.deletion.edgeMap otherEdge =
          steps.firstStep.deletion.edgeMap firstSite.second.lower :=
      mapsEq.trans firstMapLower.symm
    rcases (steps.firstStep.deletion.edgeMap_eq_iff _ _).mp mapsLower with
      otherEq | sameFirst | sameSecond
    · exact lowerNotSecond (by simpa only [otherEq] using otherMem)
    · rw [steps.firstStep.deletion_site] at sameFirst
      simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at sameFirst
      rcases sameFirst.2 with lowerEq | lowerEq
      · exact firstSite.first_lower_ne_second_lower lowerEq.symm
      · exact firstSite.first_upper_ne_second_lower lowerEq.symm
    · rw [steps.firstStep.deletion_site] at sameSecond
      simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at sameSecond
      rcases sameSecond.1 with otherEq | otherEq
      · exact lowerNotSecond (by simpa only [otherEq] using otherMem)
      · exact upperNotSecond (by simpa only [otherEq] using otherMem)
  have sourceSplice := steps.firstStep.deletion.secondReplacementForm
  rw [steps.firstStep.deletion_site] at sourceSplice
  have lowerRetained :
      firstSite.second.lower ∉ steps.secondStep.deletion.site.removedEdges := by
    simpa only [steps.secondStep.deletion_site] using lowerNotSecond
  have upperRetained :
      firstSite.second.upper ∉ steps.secondStep.deletion.site.removedEdges := by
    simpa only [steps.secondStep.deletion_site] using upperNotSecond
  have lowerForm := steps.secondStep.deletion.survivingEdgeForm_map
    ⟨firstSite.second.lower, lowerRetained⟩
  have upperForm := steps.secondStep.deletion.survivingEdgeForm_map
    ⟨firstSite.second.upper, upperRetained⟩
  have rightSplice := steps.deleteFirst.deletion.secondReplacementForm
  have rightLower : steps.deleteFirst.deletion.site.second.lower =
      steps.secondStep.deletion.edgeMap firstSite.second.lower := by
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq,
      ODeletionSite.mapOfDistinctAtomDeletion_second_lower]
  have rightUpper : steps.deleteFirst.deletion.site.second.upper =
      steps.secondStep.deletion.edgeMap firstSite.second.upper := by
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq,
      ODeletionSite.mapOfDistinctAtomDeletion_second_upper]
  rw [rightLower, rightUpper, lowerForm, upperForm] at rightSplice
  have replacementForms :
      steps.firstStep.target.incidence.edgeForm
          steps.firstStep.deletion.secondReplacement =
        steps.deleteFirst.target.incidence.edgeForm
          steps.deleteFirst.deletion.secondReplacement :=
    sourceSplice.result_unique rightSplice
  have firstMapEdge :
      steps.firstStep.deletion.edgeMap edge =
        steps.firstStep.deletion.secondReplacement := by
    rcases edgePosition with rfl | rfl
    · exact firstMapLower
    · exact firstMapUpper
  have rightMapEdge :
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge) =
        steps.deleteFirst.deletion.secondReplacement := by
    rcases edgePosition with rfl | rfl
    · calc
        steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap firstSite.second.lower) =
            steps.deleteFirst.deletion.edgeMap
              steps.deleteFirst.deletion.site.second.lower :=
          congrArg steps.deleteFirst.deletion.edgeMap rightLower.symm
        _ = steps.deleteFirst.deletion.secondReplacement :=
          steps.deleteFirst.deletion.edgeMap_second_lower
    · calc
        steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap firstSite.second.upper) =
            steps.deleteFirst.deletion.edgeMap
              steps.deleteFirst.deletion.site.second.upper :=
          congrArg steps.deleteFirst.deletion.edgeMap rightUpper.symm
        _ = steps.deleteFirst.deletion.secondReplacement :=
          steps.deleteFirst.deletion.edgeMap_second_upper
  rw [firstMapEdge, rightMapEdge]
  calc
    steps.deleteSecond.target.incidence.edgeForm
          (steps.deleteSecond.deletion.edgeMap
            steps.firstStep.deletion.secondReplacement) =
        steps.firstStep.target.incidence.edgeForm
          steps.firstStep.deletion.secondReplacement :=
      steps.deleteSecond.deletion.survivingEdgeForm_map
        ⟨steps.firstStep.deletion.secondReplacement,
          replacementRetained⟩
    _ = steps.deleteFirst.target.incidence.edgeForm
          steps.deleteFirst.deletion.secondReplacement := replacementForms

private theorem ODeletion.edgeMap_eq_of_site_first_strand
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (site : ODeletionSite source.incidence)
    (site_eq : deletion.site = site)
    {left right : source.incidence.Edge}
    (leftMem : left ∈ site.first.edges)
    (rightMem : right ∈ site.first.edges) :
    deletion.edgeMap left = deletion.edgeMap right := by
  apply (deletion.edgeMap_eq_iff left right).mpr
  apply Or.inr
  apply Or.inl
  rw [site_eq]
  exact ⟨leftMem, rightMem⟩

private theorem ODeletion.edgeMap_eq_of_site_second_strand
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (site : ODeletionSite source.incidence)
    (site_eq : deletion.site = site)
    {left right : source.incidence.Edge}
    (leftMem : left ∈ site.second.edges)
    (rightMem : right ∈ site.second.edges) :
    deletion.edgeMap left = deletion.edgeMap right := by
  apply (deletion.edgeMap_eq_iff left right).mpr
  apply Or.inr
  apply Or.inr
  rw [site_eq]
  exact ⟨leftMem, rightMem⟩

private theorem not_mem_second_of_single_inter
    {M : RawIncidence} (first second : ODeletionSite M)
    (shared edge : M.Edge)
    (intersection_eq : first.removedEdges ∩ second.removedEdges = {shared})
    (edgeMem : edge ∈ first.removedEdges)
    (edge_ne : edge ≠ shared) :
    edge ∉ second.removedEdges := by
  intro secondMem
  have interMem : edge ∈ first.removedEdges ∩ second.removedEdges :=
    Finset.mem_inter.mpr ⟨edgeMem, secondMem⟩
  rw [intersection_eq] at interMem
  exact edge_ne (by simpa using interMem)

private theorem not_mem_first_of_single_inter
    {M : RawIncidence} (first second : ODeletionSite M)
    (shared edge : M.Edge)
    (intersection_eq : first.removedEdges ∩ second.removedEdges = {shared})
    (edgeMem : edge ∈ second.removedEdges)
    (edge_ne : edge ≠ shared) :
    edge ∉ first.removedEdges := by
  intro firstMem
  have interMem : edge ∈ first.removedEdges ∩ second.removedEdges :=
    Finset.mem_inter.mpr ⟨firstMem, edgeMem⟩
  rw [intersection_eq] at interMem
  exact edge_ne (by simpa using interMem)

private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_singleForward_ff
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared firstSite.atom secondSite.atom)
    (firstPosition : shared = firstSite.first.lower)
    (secondPosition : shared = secondSite.first.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have sharedForm := steps.compositeSharedEdgeForm_eq_singleForward
    shared intersection_eq parentVia (Or.inl firstPosition)
      (Or.inl secondPosition)
  by_cases sameChain :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap shared)
  · have rightSame :=
      (steps.compositeEdgeMap_sameKernel edge shared).mp sameChain
    calc
      steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap edge)) =
          steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap shared)) :=
        congrArg steps.deleteSecond.target.incidence.edgeForm sameChain
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap shared)) := sharedForm
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap edge)) :=
        congrArg steps.deleteFirst.target.incidence.edgeForm rightSame.symm
  · have edge_ne_firstLower : edge ≠ firstSite.first.lower := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans firstPosition.symm
      rw [edgeShared]
    have edge_ne_firstUpper : edge ≠ firstSite.first.upper := by
      intro edgeEq
      apply sameChain
      apply congrArg steps.deleteSecond.deletion.edgeMap
      apply steps.firstStep.deletion.edgeMap_eq_of_site_first_strand
        firstSite steps.firstStep.deletion_site
      · rw [edgeEq]
        exact firstSite.first.upper_mem_edges
      · rw [firstPosition]
        exact firstSite.first.lower_mem_edges
    have edge_ne_secondLower : edge ≠ secondSite.first.lower := by
      intro edgeEq
      apply sameChain
      apply (steps.compositeEdgeMap_sameKernel edge shared).mpr
      apply congrArg steps.deleteFirst.deletion.edgeMap
      apply steps.secondStep.deletion.edgeMap_eq_of_site_first_strand
        secondSite steps.secondStep.deletion_site
      · rw [edgeEq]
        exact secondSite.first.lower_mem_edges
      · rw [secondPosition]
        exact secondSite.first.upper_mem_edges
    have edge_ne_secondUpper : edge ≠ secondSite.first.upper := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans secondPosition.symm
      rw [edgeShared]
    by_cases firstIndependent :
        edge = firstSite.second.lower ∨ edge = firstSite.second.upper
    · have lower_ne : firstSite.second.lower ≠ shared := by
        intro h
        exact firstSite.first_lower_ne_second_lower
          (firstPosition.symm.trans h.symm)
      have upper_ne : firstSite.second.upper ≠ shared := by
        intro h
        exact firstSite.first_lower_ne_second_upper
          (firstPosition.symm.trans h.symm)
      exact steps.compositeEdgeForm_eq_firstSecondIndependent
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.second.lower intersection_eq
          firstSite.second_lower_mem lower_ne)
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.second.upper intersection_eq
          firstSite.second_upper_mem upper_ne)
        edge firstIndependent
    · by_cases secondIndependent :
          edge = secondSite.second.lower ∨ edge = secondSite.second.upper
      · have lower_ne : secondSite.second.lower ≠ shared := by
          intro h
          exact secondSite.first_upper_ne_second_lower
            (secondPosition.symm.trans h.symm)
        have upper_ne : secondSite.second.upper ≠ shared := by
          intro h
          exact secondSite.first_upper_ne_second_upper
            (secondPosition.symm.trans h.symm)
        have swappedResult :=
          steps.swap.compositeEdgeForm_eq_firstSecondIndependent
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.second.lower intersection_eq
              secondSite.second_lower_mem lower_ne)
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.second.upper intersection_eq
              secondSite.second_upper_mem upper_ne)
            edge secondIndependent
        simpa only [ODeletionDistinctAtomSecondSteps.swap] using
          swappedResult.symm
      · apply steps.compositeEdgeForm_eq_remote edge
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact edge_ne_firstLower h
          · exact edge_ne_firstUpper h
          · exact firstIndependent (Or.inl h)
          · exact firstIndependent (Or.inr h)
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact edge_ne_secondLower h
          · exact edge_ne_secondUpper h
          · exact secondIndependent (Or.inl h)
          · exact secondIndependent (Or.inr h)

private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_singleForward_fs
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared firstSite.atom secondSite.atom)
    (firstPosition : shared = firstSite.first.lower)
    (secondPosition : shared = secondSite.second.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have sharedForm := steps.compositeSharedEdgeForm_eq_singleForward
    shared intersection_eq parentVia (Or.inl firstPosition)
      (Or.inr secondPosition)
  by_cases sameChain :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap shared)
  · have rightSame :=
      (steps.compositeEdgeMap_sameKernel edge shared).mp sameChain
    calc
      steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap edge)) =
          steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap shared)) :=
        congrArg steps.deleteSecond.target.incidence.edgeForm sameChain
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap shared)) := sharedForm
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap edge)) :=
        congrArg steps.deleteFirst.target.incidence.edgeForm rightSame.symm
  · have edge_ne_firstLower : edge ≠ firstSite.first.lower := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans firstPosition.symm
      rw [edgeShared]
    have edge_ne_firstUpper : edge ≠ firstSite.first.upper := by
      intro edgeEq
      apply sameChain
      apply congrArg steps.deleteSecond.deletion.edgeMap
      apply steps.firstStep.deletion.edgeMap_eq_of_site_first_strand
        firstSite steps.firstStep.deletion_site
      · rw [edgeEq]
        exact firstSite.first.upper_mem_edges
      · rw [firstPosition]
        exact firstSite.first.lower_mem_edges
    have edge_ne_secondLower : edge ≠ secondSite.second.lower := by
      intro edgeEq
      apply sameChain
      apply (steps.compositeEdgeMap_sameKernel edge shared).mpr
      apply congrArg steps.deleteFirst.deletion.edgeMap
      apply steps.secondStep.deletion.edgeMap_eq_of_site_second_strand
        secondSite steps.secondStep.deletion_site
      · rw [edgeEq]
        exact secondSite.second.lower_mem_edges
      · rw [secondPosition]
        exact secondSite.second.upper_mem_edges
    have edge_ne_secondUpper : edge ≠ secondSite.second.upper := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans secondPosition.symm
      rw [edgeShared]
    by_cases firstIndependent :
        edge = firstSite.second.lower ∨ edge = firstSite.second.upper
    · have lower_ne : firstSite.second.lower ≠ shared := by
        intro h
        exact firstSite.first_lower_ne_second_lower
          (firstPosition.symm.trans h.symm)
      have upper_ne : firstSite.second.upper ≠ shared := by
        intro h
        exact firstSite.first_lower_ne_second_upper
          (firstPosition.symm.trans h.symm)
      exact steps.compositeEdgeForm_eq_firstSecondIndependent
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.second.lower intersection_eq
          firstSite.second_lower_mem lower_ne)
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.second.upper intersection_eq
          firstSite.second_upper_mem upper_ne)
        edge firstIndependent
    · by_cases secondIndependent :
          edge = secondSite.first.lower ∨ edge = secondSite.first.upper
      · have lower_ne : secondSite.first.lower ≠ shared := by
          intro h
          exact secondSite.first_lower_ne_second_upper
            (h.trans secondPosition)
        have upper_ne : secondSite.first.upper ≠ shared := by
          intro h
          exact secondSite.first_upper_ne_second_upper
            (h.trans secondPosition)
        have swappedResult :=
          steps.swap.compositeEdgeForm_eq_firstFirstIndependent
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.first.lower intersection_eq
              secondSite.first_lower_mem lower_ne)
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.first.upper intersection_eq
              secondSite.first_upper_mem upper_ne)
            edge secondIndependent
        simpa only [ODeletionDistinctAtomSecondSteps.swap] using
          swappedResult.symm
      · apply steps.compositeEdgeForm_eq_remote edge
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact edge_ne_firstLower h
          · exact edge_ne_firstUpper h
          · exact firstIndependent (Or.inl h)
          · exact firstIndependent (Or.inr h)
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact secondIndependent (Or.inl h)
          · exact secondIndependent (Or.inr h)
          · exact edge_ne_secondLower h
          · exact edge_ne_secondUpper h

private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_singleForward_sf
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared firstSite.atom secondSite.atom)
    (firstPosition : shared = firstSite.second.lower)
    (secondPosition : shared = secondSite.first.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have sharedForm := steps.compositeSharedEdgeForm_eq_singleForward
    shared intersection_eq parentVia (Or.inr firstPosition)
      (Or.inl secondPosition)
  by_cases sameChain :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap shared)
  · have rightSame :=
      (steps.compositeEdgeMap_sameKernel edge shared).mp sameChain
    calc
      steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap edge)) =
          steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap shared)) :=
        congrArg steps.deleteSecond.target.incidence.edgeForm sameChain
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap shared)) := sharedForm
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap edge)) :=
        congrArg steps.deleteFirst.target.incidence.edgeForm rightSame.symm
  · have edge_ne_firstLower : edge ≠ firstSite.second.lower := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans firstPosition.symm
      rw [edgeShared]
    have edge_ne_firstUpper : edge ≠ firstSite.second.upper := by
      intro edgeEq
      apply sameChain
      apply congrArg steps.deleteSecond.deletion.edgeMap
      apply steps.firstStep.deletion.edgeMap_eq_of_site_second_strand
        firstSite steps.firstStep.deletion_site
      · rw [edgeEq]
        exact firstSite.second.upper_mem_edges
      · rw [firstPosition]
        exact firstSite.second.lower_mem_edges
    have edge_ne_secondLower : edge ≠ secondSite.first.lower := by
      intro edgeEq
      apply sameChain
      apply (steps.compositeEdgeMap_sameKernel edge shared).mpr
      apply congrArg steps.deleteFirst.deletion.edgeMap
      apply steps.secondStep.deletion.edgeMap_eq_of_site_first_strand
        secondSite steps.secondStep.deletion_site
      · rw [edgeEq]
        exact secondSite.first.lower_mem_edges
      · rw [secondPosition]
        exact secondSite.first.upper_mem_edges
    have edge_ne_secondUpper : edge ≠ secondSite.first.upper := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans secondPosition.symm
      rw [edgeShared]
    by_cases firstIndependent :
        edge = firstSite.first.lower ∨ edge = firstSite.first.upper
    · have lower_ne : firstSite.first.lower ≠ shared := by
        intro h
        exact firstSite.first_lower_ne_second_lower
          (h.trans firstPosition)
      have upper_ne : firstSite.first.upper ≠ shared := by
        intro h
        exact firstSite.first_upper_ne_second_lower
          (h.trans firstPosition)
      exact steps.compositeEdgeForm_eq_firstFirstIndependent
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.first.lower intersection_eq
          firstSite.first_lower_mem lower_ne)
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.first.upper intersection_eq
          firstSite.first_upper_mem upper_ne)
        edge firstIndependent
    · by_cases secondIndependent :
          edge = secondSite.second.lower ∨ edge = secondSite.second.upper
      · have lower_ne : secondSite.second.lower ≠ shared := by
          intro h
          exact secondSite.first_upper_ne_second_lower
            (secondPosition.symm.trans h.symm)
        have upper_ne : secondSite.second.upper ≠ shared := by
          intro h
          exact secondSite.first_upper_ne_second_upper
            (secondPosition.symm.trans h.symm)
        have swappedResult :=
          steps.swap.compositeEdgeForm_eq_firstSecondIndependent
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.second.lower intersection_eq
              secondSite.second_lower_mem lower_ne)
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.second.upper intersection_eq
              secondSite.second_upper_mem upper_ne)
            edge secondIndependent
        simpa only [ODeletionDistinctAtomSecondSteps.swap] using
          swappedResult.symm
      · apply steps.compositeEdgeForm_eq_remote edge
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact firstIndependent (Or.inl h)
          · exact firstIndependent (Or.inr h)
          · exact edge_ne_firstLower h
          · exact edge_ne_firstUpper h
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact edge_ne_secondLower h
          · exact edge_ne_secondUpper h
          · exact secondIndependent (Or.inl h)
          · exact secondIndependent (Or.inr h)

private theorem
    ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_singleForward_ss
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared firstSite.atom secondSite.atom)
    (firstPosition : shared = firstSite.second.lower)
    (secondPosition : shared = secondSite.second.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have sharedForm := steps.compositeSharedEdgeForm_eq_singleForward
    shared intersection_eq parentVia (Or.inr firstPosition)
      (Or.inr secondPosition)
  by_cases sameChain :
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap shared)
  · have rightSame :=
      (steps.compositeEdgeMap_sameKernel edge shared).mp sameChain
    calc
      steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap edge)) =
          steps.deleteSecond.target.incidence.edgeForm
            (steps.deleteSecond.deletion.edgeMap
              (steps.firstStep.deletion.edgeMap shared)) :=
        congrArg steps.deleteSecond.target.incidence.edgeForm sameChain
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap shared)) := sharedForm
      _ = steps.deleteFirst.target.incidence.edgeForm
            (steps.deleteFirst.deletion.edgeMap
              (steps.secondStep.deletion.edgeMap edge)) :=
        congrArg steps.deleteFirst.target.incidence.edgeForm rightSame.symm
  · have edge_ne_firstLower : edge ≠ firstSite.second.lower := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans firstPosition.symm
      rw [edgeShared]
    have edge_ne_firstUpper : edge ≠ firstSite.second.upper := by
      intro edgeEq
      apply sameChain
      apply congrArg steps.deleteSecond.deletion.edgeMap
      apply steps.firstStep.deletion.edgeMap_eq_of_site_second_strand
        firstSite steps.firstStep.deletion_site
      · rw [edgeEq]
        exact firstSite.second.upper_mem_edges
      · rw [firstPosition]
        exact firstSite.second.lower_mem_edges
    have edge_ne_secondLower : edge ≠ secondSite.second.lower := by
      intro edgeEq
      apply sameChain
      apply (steps.compositeEdgeMap_sameKernel edge shared).mpr
      apply congrArg steps.deleteFirst.deletion.edgeMap
      apply steps.secondStep.deletion.edgeMap_eq_of_site_second_strand
        secondSite steps.secondStep.deletion_site
      · rw [edgeEq]
        exact secondSite.second.lower_mem_edges
      · rw [secondPosition]
        exact secondSite.second.upper_mem_edges
    have edge_ne_secondUpper : edge ≠ secondSite.second.upper := by
      intro edgeEq
      apply sameChain
      have edgeShared : edge = shared := edgeEq.trans secondPosition.symm
      rw [edgeShared]
    by_cases firstIndependent :
        edge = firstSite.first.lower ∨ edge = firstSite.first.upper
    · have lower_ne : firstSite.first.lower ≠ shared := by
        intro h
        exact firstSite.first_lower_ne_second_lower
          (h.trans firstPosition)
      have upper_ne : firstSite.first.upper ≠ shared := by
        intro h
        exact firstSite.first_upper_ne_second_lower
          (h.trans firstPosition)
      exact steps.compositeEdgeForm_eq_firstFirstIndependent
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.first.lower intersection_eq
          firstSite.first_lower_mem lower_ne)
        (not_mem_second_of_single_inter firstSite secondSite shared
          firstSite.first.upper intersection_eq
          firstSite.first_upper_mem upper_ne)
        edge firstIndependent
    · by_cases secondIndependent :
          edge = secondSite.first.lower ∨ edge = secondSite.first.upper
      · have lower_ne : secondSite.first.lower ≠ shared := by
          intro h
          exact secondSite.first_lower_ne_second_upper
            (h.trans secondPosition)
        have upper_ne : secondSite.first.upper ≠ shared := by
          intro h
          exact secondSite.first_upper_ne_second_upper
            (h.trans secondPosition)
        have swappedResult :=
          steps.swap.compositeEdgeForm_eq_firstFirstIndependent
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.first.lower intersection_eq
              secondSite.first_lower_mem lower_ne)
            (not_mem_first_of_single_inter firstSite secondSite shared
              secondSite.first.upper intersection_eq
              secondSite.first_upper_mem upper_ne)
            edge secondIndependent
        simpa only [ODeletionDistinctAtomSecondSteps.swap] using
          swappedResult.symm
      · apply steps.compositeEdgeForm_eq_remote edge
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact firstIndependent (Or.inl h)
          · exact firstIndependent (Or.inr h)
          · exact edge_ne_firstLower h
          · exact edge_ne_firstUpper h
        · intro edgeMem
          rw [ODeletionSite.mem_removedEdges_iff] at edgeMem
          rcases edgeMem with h | h | h | h
          · exact secondIndependent (Or.inl h)
          · exact secondIndependent (Or.inr h)
          · exact edge_ne_secondLower h
          · exact edge_ne_secondUpper h

/-- Every source edge has the same final edge form in the two deletion
orders for a forward singleton overlap. -/
theorem ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_singleForward
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared firstSite.atom secondSite.atom)
    (firstPosition :
      shared = firstSite.first.lower ∨
        shared = firstSite.second.lower)
    (secondPosition :
      shared = secondSite.first.upper ∨
        shared = secondSite.second.upper)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  rcases firstPosition with firstPosition | firstPosition
  · rcases secondPosition with secondPosition | secondPosition
    · exact steps.compositeEdgeForm_eq_singleForward_ff
        shared intersection_eq parentVia firstPosition secondPosition edge
    · exact steps.compositeEdgeForm_eq_singleForward_fs
        shared intersection_eq parentVia firstPosition secondPosition edge
  · rcases secondPosition with secondPosition | secondPosition
    · exact steps.compositeEdgeForm_eq_singleForward_sf
        shared intersection_eq parentVia firstPosition secondPosition edge
    · exact steps.compositeEdgeForm_eq_singleForward_ss
        shared intersection_eq parentVia firstPosition secondPosition edge

/-- Every source edge has the same final edge form in the two deletion
orders for a backward singleton overlap. -/
theorem ODeletionDistinctAtomSecondSteps.compositeEdgeForm_eq_singleBackward
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (shared : source.incidence.Edge)
    (intersection_eq :
      firstSite.removedEdges ∩ secondSite.removedEdges = {shared})
    (parentVia : source.incidence.ParentVia
      shared secondSite.atom firstSite.atom)
    (firstPosition :
      shared = firstSite.first.upper ∨
        shared = firstSite.second.upper)
    (secondPosition :
      shared = secondSite.first.lower ∨
        shared = secondSite.second.lower)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) := by
  have swappedIntersection :
      secondSite.removedEdges ∩ firstSite.removedEdges = {shared} := by
    rw [Finset.inter_comm]
    exact intersection_eq
  have swappedResult :=
    steps.swap.compositeEdgeForm_eq_singleForward
      shared swappedIntersection parentVia secondPosition firstPosition edge
  simpa only [ODeletionDistinctAtomSecondSteps.swap] using
    swappedResult.symm


end

end Boltzmann.Molecule
