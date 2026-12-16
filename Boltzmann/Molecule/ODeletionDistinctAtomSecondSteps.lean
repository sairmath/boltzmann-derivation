module

public import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification
public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# Canonical second steps for distinct-atom O-deletion peaks

Definition 3.10 removes an O-atom and reconnects each of its two particle
strands.  This file proves that a second O-site at a distinct atom survives
that surgery even when the sites share one or two bonds.  It then constructs
both canonical second deletions.  No final-target coherence is assumed.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private theorem ODeletion.edgeMap_injOn_other_removedEdges_of_atom_ne
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    Set.InjOn deletion.edgeMap
      {edge | edge ∈ other.removedEdges} := by
  rcases deletion.site.shared_edges_uniform_orientation
      deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic other hatoms with
    hforward | hbackward
  · intro first firstMem second secondMem mapsEq
    rcases (deletion.edgeMap_eq_iff first second).mp mapsEq with
      hEq | hFirst | hSecond
    · exact hEq
    · simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at hFirst
      rcases hFirst with ⟨rfl | rfl, rfl | rfl⟩
      · rfl
      · have upperBottom :=
          (hforward deletion.site.first.upper
            (Finset.mem_inter.mpr
              ⟨deletion.site.first_upper_mem, secondMem⟩)).1
        rcases (deletion.site.bottom_edges _).mp upperBottom with h | h
        · exact False.elim
            (deletion.site.first_lower_ne_first_upper h.symm)
        · exact False.elim
            (deletion.site.first_upper_ne_second_lower h)
      · have upperBottom :=
          (hforward deletion.site.first.upper
            (Finset.mem_inter.mpr
              ⟨deletion.site.first_upper_mem, firstMem⟩)).1
        rcases (deletion.site.bottom_edges _).mp upperBottom with h | h
        · exact False.elim
            (deletion.site.first_lower_ne_first_upper h.symm)
        · exact False.elim
            (deletion.site.first_upper_ne_second_lower h)
      · rfl
    · simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at hSecond
      rcases hSecond with ⟨rfl | rfl, rfl | rfl⟩
      · rfl
      · have upperBottom :=
          (hforward deletion.site.second.upper
            (Finset.mem_inter.mpr
              ⟨deletion.site.second_upper_mem, secondMem⟩)).1
        rcases (deletion.site.bottom_edges _).mp upperBottom with h | h
        · exact False.elim
            (deletion.site.first_lower_ne_second_upper h.symm)
        · exact False.elim
            (deletion.site.second_lower_ne_second_upper h.symm)
      · have upperBottom :=
          (hforward deletion.site.second.upper
            (Finset.mem_inter.mpr
              ⟨deletion.site.second_upper_mem, firstMem⟩)).1
        rcases (deletion.site.bottom_edges _).mp upperBottom with h | h
        · exact False.elim
            (deletion.site.first_lower_ne_second_upper h.symm)
        · exact False.elim
            (deletion.site.second_lower_ne_second_upper h.symm)
      · rfl
  · intro first firstMem second secondMem mapsEq
    rcases (deletion.edgeMap_eq_iff first second).mp mapsEq with
      hEq | hFirst | hSecond
    · exact hEq
    · simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at hFirst
      rcases hFirst with ⟨rfl | rfl, rfl | rfl⟩
      · rfl
      · have lowerTop :=
          (hbackward deletion.site.first.lower
            (Finset.mem_inter.mpr
              ⟨deletion.site.first_lower_mem, firstMem⟩)).1
        rcases (deletion.site.top_edges _).mp lowerTop with h | h
        · exact False.elim
            (deletion.site.first_lower_ne_first_upper h)
        · exact False.elim
            (deletion.site.first_lower_ne_second_upper h)
      · have lowerTop :=
          (hbackward deletion.site.first.lower
            (Finset.mem_inter.mpr
              ⟨deletion.site.first_lower_mem, secondMem⟩)).1
        rcases (deletion.site.top_edges _).mp lowerTop with h | h
        · exact False.elim
            (deletion.site.first_lower_ne_first_upper h)
        · exact False.elim
            (deletion.site.first_lower_ne_second_upper h)
      · rfl
    · simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at hSecond
      rcases hSecond with ⟨rfl | rfl, rfl | rfl⟩
      · rfl
      · have lowerTop :=
          (hbackward deletion.site.second.lower
            (Finset.mem_inter.mpr
              ⟨deletion.site.second_lower_mem, firstMem⟩)).1
        rcases (deletion.site.top_edges _).mp lowerTop with h | h
        · exact False.elim
            (deletion.site.first_upper_ne_second_lower h.symm)
        · exact False.elim
            (deletion.site.second_lower_ne_second_upper h)
      · have lowerTop :=
          (hbackward deletion.site.second.lower
            (Finset.mem_inter.mpr
              ⟨deletion.site.second_lower_mem, secondMem⟩)).1
        rcases (deletion.site.top_edges _).mp lowerTop with h | h
        · exact False.elim
            (deletion.site.first_upper_ne_second_lower h.symm)
        · exact False.elim
            (deletion.site.second_lower_ne_second_upper h)
      · rfl

/-- Exact transport of any O-site at a distinct atom through a certified
deletion.  Unlike the existing disjoint transport, shared bond identities are
allowed; the edge map is injective on the other site's four-edge fiber by
parent acyclicity and uniform overlap orientation. -/
def ODeletionSite.mapOfDistinctAtomDeletion
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    ODeletionSite target.incidence := by
  have otherAtom_ne : other.atom ≠ deletion.site.atom := hatoms.symm
  let targetAtom : target.incidence.Atom :=
    deletion.atomEquiv ⟨other.atom, otherAtom_ne⟩
  let firstStrand : OStrandAt target.incidence targetAtom := {
    lower := deletion.edgeMap other.first.lower
    upper := deletion.edgeMap other.first.upper
    serial := deletion.serialAt_map other.atom otherAtom_ne other.first.serial
  }
  let secondStrand : OStrandAt target.incidence targetAtom := {
    lower := deletion.edgeMap other.second.lower
    upper := deletion.edgeMap other.second.upper
    serial := deletion.serialAt_map other.atom otherAtom_ne other.second.serial
  }
  have mapInj :=
    deletion.edgeMap_injOn_other_removedEdges_of_atom_ne other hatoms
  have map_ne {firstEdge secondEdge : source.incidence.Edge}
      (firstMem : firstEdge ∈ other.removedEdges)
      (secondMem : secondEdge ∈ other.removedEdges)
      (source_ne : firstEdge ≠ secondEdge) :
      deletion.edgeMap firstEdge ≠ deletion.edgeMap secondEdge := by
    intro mapsEq
    exact source_ne (mapInj firstMem secondMem mapsEq)
  have firstLower_ne_firstUpper :=
    map_ne other.first_lower_mem other.first_upper_mem
      other.first_lower_ne_first_upper
  have firstLower_ne_secondLower :=
    map_ne other.first_lower_mem other.second_lower_mem
      other.first_lower_ne_second_lower
  have firstLower_ne_secondUpper :=
    map_ne other.first_lower_mem other.second_upper_mem
      other.first_lower_ne_second_upper
  have firstUpper_ne_secondLower :=
    map_ne other.first_upper_mem other.second_lower_mem
      other.first_upper_ne_second_lower
  have firstUpper_ne_secondUpper :=
    map_ne other.first_upper_mem other.second_upper_mem
      other.first_upper_ne_second_upper
  have secondLower_ne_secondUpper :=
    map_ne other.second_lower_mem other.second_upper_mem
      other.second_lower_ne_second_upper
  exact {
    atom := targetAtom
    isO := (deletion.atomKind_map ⟨other.atom, otherAtom_ne⟩).trans other.isO
    first := firstStrand
    second := secondStrand
    bottom_edges := by
      intro edge
      constructor
      · intro incidence
        rcases deletion.exists_edgeAtAtomOnSide_of_target
            targetAtom .bottom edge incidence with
          ⟨sourceEdge, sourceIncidence, edgeMap_eq⟩
        have sourceAtom_eq :
            (deletion.atomEquiv.symm targetAtom).1 = other.atom := by
          simp [targetAtom]
        have sourceIncidenceOther :
            source.incidence.EdgeAtAtomOnSide
              other.atom .bottom sourceEdge := by
          simpa only [sourceAtom_eq] using sourceIncidence
        rcases (other.bottom_edges sourceEdge).mp sourceIncidenceOther with
          rfl | rfl
        · exact Or.inl edgeMap_eq.symm
        · exact Or.inr edgeMap_eq.symm
      · rintro (rfl | rfl)
        · exact firstStrand.serial.1
        · exact secondStrand.serial.1
    top_edges := by
      intro edge
      constructor
      · intro incidence
        rcases deletion.exists_edgeAtAtomOnSide_of_target
            targetAtom .top edge incidence with
          ⟨sourceEdge, sourceIncidence, edgeMap_eq⟩
        have sourceAtom_eq :
            (deletion.atomEquiv.symm targetAtom).1 = other.atom := by
          simp [targetAtom]
        have sourceIncidenceOther :
            source.incidence.EdgeAtAtomOnSide other.atom .top sourceEdge := by
          simpa only [sourceAtom_eq] using sourceIncidence
        rcases (other.top_edges sourceEdge).mp sourceIncidenceOther with
          rfl | rfl
        · exact Or.inl edgeMap_eq.symm
        · exact Or.inr edgeMap_eq.symm
      · rintro (rfl | rfl)
        · exact firstStrand.serial.2.1
        · exact secondStrand.serial.2.1
    four_edges := by
      simp [firstStrand, secondStrand, firstLower_ne_firstUpper,
        firstLower_ne_secondLower, firstLower_ne_secondUpper,
        firstUpper_ne_secondLower, firstUpper_ne_secondUpper,
        secondLower_ne_secondUpper]
    distinct_lines := by
      intro targetLines_eq
      apply other.distinct_lines
      apply deletion.lineEquiv.injective
      calc
        deletion.lineEquiv
            (source.incidence.lineOfEdge other.first.lower) =
            target.incidence.lineOfEdge
              (deletion.edgeMap other.first.lower) :=
          (deletion.lineOfEdge_map other.first.lower).symm
        _ = target.incidence.lineOfEdge
              (deletion.edgeMap other.second.lower) := targetLines_eq
        _ = deletion.lineEquiv
            (source.incidence.lineOfEdge other.second.lower) :=
          deletion.lineOfEdge_map other.second.lower
  }

@[simp] theorem ODeletionSite.mapOfDistinctAtomDeletion_atom
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).atom =
      deletion.atomEquiv ⟨other.atom, hatoms.symm⟩ := by
  rfl

@[simp] theorem ODeletionSite.mapOfDistinctAtomDeletion_first_lower
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).first.lower =
      deletion.edgeMap other.first.lower := by
  rfl

@[simp] theorem ODeletionSite.mapOfDistinctAtomDeletion_first_upper
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).first.upper =
      deletion.edgeMap other.first.upper := by
  rfl

@[simp] theorem ODeletionSite.mapOfDistinctAtomDeletion_second_lower
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).second.lower =
      deletion.edgeMap other.second.lower := by
  rfl

@[simp] theorem ODeletionSite.mapOfDistinctAtomDeletion_second_upper
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).second.upper =
      deletion.edgeMap other.second.upper := by
  rfl

theorem ODeletionSite.removedEdges_mapOfDistinctAtomDeletion
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).removedEdges =
      other.removedEdges.image deletion.edgeMap := by
  ext edge
  simp only [ODeletionSite.mem_removedEdges_iff,
    mapOfDistinctAtomDeletion_first_lower,
    mapOfDistinctAtomDeletion_first_upper,
    mapOfDistinctAtomDeletion_second_lower,
    mapOfDistinctAtomDeletion_second_upper, Finset.mem_image]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨other.first.lower, Or.inl rfl, rfl⟩
    · exact ⟨other.first.upper, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨other.second.lower,
        Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨other.second.upper,
        Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  · rintro ⟨sourceEdge, sourceMem, rfl⟩
    rcases sourceMem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private def OSpliceEligible (form : EdgeForm) : Prop :=
  form = .bond ∨ form = .nonemptyEnd .free

private theorem OSpliceEdgeForms.first_eligible
    {first second result : EdgeForm}
    (splice : OSpliceEdgeForms first second result) :
    OSpliceEligible first := by
  cases splice <;> simp [OSpliceEligible]

private theorem OSpliceEdgeForms.second_eligible
    {first second result : EdgeForm}
    (splice : OSpliceEdgeForms first second result) :
    OSpliceEligible second := by
  exact splice.symm.first_eligible

private theorem exists_oSpliceEdgeForms_of_eligible
    {first second : EdgeForm}
    (firstEligible : OSpliceEligible first)
    (secondEligible : OSpliceEligible second) :
    ∃ result, OSpliceEdgeForms first second result := by
  rcases firstEligible with hfirst | hfirst <;>
    rcases secondEligible with hsecond | hsecond <;>
    subst first <;> subst second
  · exact ⟨.bond, .bondBond⟩
  · exact ⟨.nonemptyEnd .free, .bondFree⟩
  · exact ⟨.nonemptyEnd .free, .freeBond⟩
  · exact ⟨.emptyEnd, .freeFree⟩

private theorem ODeletion.mapped_other_edge_eligible
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom)
    (edge : source.incidence.Edge)
    (edgeMem : edge ∈ other.removedEdges)
    (sourceEligible : OSpliceEligible (source.incidence.edgeForm edge)) :
    OSpliceEligible
      (target.incidence.edgeForm (deletion.edgeMap edge)) := by
  by_cases retained : edge ∉ deletion.site.removedEdges
  · have formMap := deletion.survivingEdgeForm_map ⟨edge, retained⟩
    rw [formMap]
    exact sourceEligible
  · have deletionMem : edge ∈ deletion.site.removedEdges :=
      Classical.not_not.mp retained
    have sharedMem :
        edge ∈ deletion.site.removedEdges ∩ other.removedEdges :=
      Finset.mem_inter.mpr ⟨deletionMem, edgeMem⟩
    have edgeBond : source.incidence.edgeForm edge = .bond :=
      deletion.site.shared_edge_is_bond
        deletion.sourceWellFormed.linePathWellFormed other hatoms sharedMem
    rcases (deletion.site.mem_removedEdges_iff edge).mp deletionMem with
      hfirstLower | hfirstUpper | hsecondLower | hsecondUpper
    · subst edge
      rw [deletion.edgeMap_first_lower]
      rcases deletion.firstReplacement_form_cases with
        resultBond | resultFree | resultEmpty
      · exact Or.inl resultBond
      · exact Or.inr resultFree
      · exfalso
        rw [deletion.firstReplacement_isEmptyEnd_iff] at resultEmpty
        rw [edgeBond] at resultEmpty
        simp at resultEmpty
    · subst edge
      rw [deletion.edgeMap_first_upper]
      rcases deletion.firstReplacement_form_cases with
        resultBond | resultFree | resultEmpty
      · exact Or.inl resultBond
      · exact Or.inr resultFree
      · exfalso
        rw [deletion.firstReplacement_isEmptyEnd_iff] at resultEmpty
        rw [edgeBond] at resultEmpty
        simp at resultEmpty
    · subst edge
      rw [deletion.edgeMap_second_lower]
      rcases deletion.secondReplacement_form_cases with
        resultBond | resultFree | resultEmpty
      · exact Or.inl resultBond
      · exact Or.inr resultFree
      · exfalso
        rw [deletion.secondReplacement_isEmptyEnd_iff] at resultEmpty
        rw [edgeBond] at resultEmpty
        simp at resultEmpty
    · subst edge
      rw [deletion.edgeMap_second_upper]
      rcases deletion.secondReplacement_form_cases with
        resultBond | resultFree | resultEmpty
      · exact Or.inl resultBond
      · exact Or.inr resultFree
      · exfalso
        rw [deletion.secondReplacement_isEmptyEnd_iff] at resultEmpty
        rw [edgeBond] at resultEmpty
        simp at resultEmpty

/-- Splice admissibility of a distinct site survives even an overlapping
deletion.  A shared selected edge is necessarily a bond, so its replacement
cannot be the empty-end result of a free/free splice. -/
theorem ODeletionSite.spliceAdmissible_mapOfDistinctAtomDeletion
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (hatoms : deletion.site.atom ≠ other.atom)
    (admissible : other.SpliceAdmissible) :
    (other.mapOfDistinctAtomDeletion deletion hatoms).SpliceAdmissible := by
  rcases admissible with
    ⟨⟨firstResult, firstSplice⟩, ⟨secondResult, secondSplice⟩⟩
  have firstLowerEligible := deletion.mapped_other_edge_eligible
    other hatoms other.first.lower other.first_lower_mem
      firstSplice.first_eligible
  have firstUpperEligible := deletion.mapped_other_edge_eligible
    other hatoms other.first.upper other.first_upper_mem
      firstSplice.second_eligible
  have secondLowerEligible := deletion.mapped_other_edge_eligible
    other hatoms other.second.lower other.second_lower_mem
      secondSplice.first_eligible
  have secondUpperEligible := deletion.mapped_other_edge_eligible
    other hatoms other.second.upper other.second_upper_mem
      secondSplice.second_eligible
  constructor
  · simpa only [mapOfDistinctAtomDeletion_first_lower,
      mapOfDistinctAtomDeletion_first_upper] using
      exists_oSpliceEdgeForms_of_eligible
        firstLowerEligible firstUpperEligible
  · simpa only [mapOfDistinctAtomDeletion_second_lower,
      mapOfDistinctAtomDeletion_second_upper] using
      exists_oSpliceEdgeForms_of_eligible
        secondLowerEligible secondUpperEligible

/-- Both orders of a distinct-atom peak, including the exact transported
second sites and certified second deletions.  This is the complete surgery
part of a local diamond; it intentionally stores no comparison between the
two final targets. -/
structure ODeletionDistinctAtomSecondSteps
    (source : MoleculeData)
    (firstSite secondSite : ODeletionSite source.incidence)
    (hatoms : firstSite.atom ≠ secondSite.atom) where
  firstStep : ODeletionAtSiteResult source firstSite
  secondStep : ODeletionAtSiteResult source secondSite
  secondSiteAfterFirst : ODeletionSite firstStep.target.incidence
  firstSiteAfterSecond : ODeletionSite secondStep.target.incidence
  secondSiteAfterFirst_eq :
    secondSiteAfterFirst =
      secondSite.mapOfDistinctAtomDeletion firstStep.deletion (by
        simpa only [firstStep.deletion_site] using hatoms)
  firstSiteAfterSecond_eq :
    firstSiteAfterSecond =
      firstSite.mapOfDistinctAtomDeletion secondStep.deletion (by
        simpa only [secondStep.deletion_site] using hatoms.symm)
  deleteSecond :
    ODeletionAtSiteResult firstStep.target secondSiteAfterFirst
  deleteFirst :
    ODeletionAtSiteResult secondStep.target firstSiteAfterSecond

/-- Canonical Definition 3.10 surgery supplies both second steps of every
distinct-atom admissible peak, whether its sites are disjoint or overlap. -/
noncomputable def canonicalODeletionDistinctAtomSecondSteps
    (source : MoleculeData)
    (firstSite secondSite : ODeletionSite source.incidence)
    (sourceWellFormed : source.WellFormed)
    (firstAdmissible : firstSite.SpliceAdmissible)
    (secondAdmissible : secondSite.SpliceAdmissible)
    (hatoms : firstSite.atom ≠ secondSite.atom) :
    ODeletionDistinctAtomSecondSteps source firstSite secondSite hatoms := by
  let firstStep := canonicalODeletionAtSiteResult
    source firstSite sourceWellFormed firstAdmissible
  let secondStep := canonicalODeletionAtSiteResult
    source secondSite sourceWellFormed secondAdmissible
  have firstDeletion_atoms :
      firstStep.deletion.site.atom ≠ secondSite.atom := by
    simpa only [firstStep.deletion_site] using hatoms
  have secondDeletion_atoms :
      secondStep.deletion.site.atom ≠ firstSite.atom := by
    simpa only [secondStep.deletion_site] using hatoms.symm
  let secondSiteAfterFirst := secondSite.mapOfDistinctAtomDeletion
    firstStep.deletion firstDeletion_atoms
  let firstSiteAfterSecond := firstSite.mapOfDistinctAtomDeletion
    secondStep.deletion secondDeletion_atoms
  have secondAfterFirstAdmissible :
      secondSiteAfterFirst.SpliceAdmissible :=
    secondSite.spliceAdmissible_mapOfDistinctAtomDeletion
      firstStep.deletion firstDeletion_atoms secondAdmissible
  have firstAfterSecondAdmissible :
      firstSiteAfterSecond.SpliceAdmissible :=
    firstSite.spliceAdmissible_mapOfDistinctAtomDeletion
      secondStep.deletion secondDeletion_atoms firstAdmissible
  let deleteSecond := canonicalODeletionAtSiteResult
    firstStep.target secondSiteAfterFirst firstStep.target_wellFormed
      secondAfterFirstAdmissible
  let deleteFirst := canonicalODeletionAtSiteResult
    secondStep.target firstSiteAfterSecond secondStep.target_wellFormed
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

/-- Each of the four classified nonempty overlap shapes has both canonical
second deletions.  The shape witness is retained to make the critical-pair
scope explicit; persistence itself only needs distinct atoms. -/
theorem ODeletionSite.OverlapShape.canonicalSecondSteps
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    (shape : ODeletionSite.OverlapShape firstSite secondSite)
    (sourceWellFormed : source.WellFormed)
    (firstAdmissible : firstSite.SpliceAdmissible)
    (secondAdmissible : secondSite.SpliceAdmissible)
    (hatoms : firstSite.atom ≠ secondSite.atom) :
    Nonempty
      (ODeletionDistinctAtomSecondSteps
        source firstSite secondSite hatoms) := by
  cases shape <;>
    exact ⟨canonicalODeletionDistinctAtomSecondSteps source
      firstSite secondSite sourceWellFormed firstAdmissible
      secondAdmissible hatoms⟩


end

end Boltzmann.Molecule
