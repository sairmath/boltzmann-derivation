module

public import Boltzmann.Molecule.ODeletionSameAtomTargetIso

/-!
# Transport of an edge-disjoint O-deletion site

An O-deletion preserves every other deletion site whose four removed edges
are disjoint from the first site. This module constructs the transported site
and records its exact atom, edge, and removed-edge maps. It does not assert
that a deletion at the transported site has a target.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- Edge-disjoint O-sites necessarily delete distinct atoms. -/
theorem ODeletionSite.atom_ne_of_removedEdges_disjoint
    {M : RawIncidence}
    (first second : ODeletionSite M)
    (disjoint : Disjoint first.removedEdges second.removedEdges) :
    first.atom ≠ second.atom := by
  intro atom_eq
  have secondLowerAtFirst :
      M.EdgeAtAtomOnSide first.atom .bottom second.first.lower := by
    simpa only [atom_eq] using second.first.serial.1
  have inFirst : second.first.lower ∈ first.removedEdges :=
    first.edgeAtAtom_mem_removedEdges secondLowerAtFirst
  have inSecond : second.first.lower ∈ second.removedEdges :=
    second.first_lower_mem
  exact (Finset.disjoint_left.mp disjoint) inFirst inSecond

/-- A deletion transports any edge-disjoint O-site to an exact O-site in its
target. This proves persistence of the second redex, but not existence of the
second deletion target. -/
def ODeletionSite.mapOfDisjointDeletion
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    ODeletionSite target.incidence := by
  have atom_ne : other.atom ≠ deletion.site.atom :=
    (deletion.site.atom_ne_of_removedEdges_disjoint other disjoint).symm
  let targetAtom : target.incidence.Atom :=
    deletion.atomEquiv ⟨other.atom, atom_ne⟩
  let firstStrand : OStrandAt target.incidence targetAtom := {
    lower := deletion.edgeMap other.first.lower
    upper := deletion.edgeMap other.first.upper
    serial := deletion.serialAt_map other.atom atom_ne other.first.serial
  }
  let secondStrand : OStrandAt target.incidence targetAtom := {
    lower := deletion.edgeMap other.second.lower
    upper := deletion.edgeMap other.second.upper
    serial := deletion.serialAt_map other.atom atom_ne other.second.serial
  }
  have retained (edge : source.incidence.Edge)
      (edge_mem : edge ∈ other.removedEdges) :
      edge ∉ deletion.site.removedEdges := by
    intro edge_mem_deletion
    exact (Finset.disjoint_left.mp disjoint) edge_mem_deletion edge_mem
  have map_ne {firstEdge secondEdge : source.incidence.Edge}
      (first_mem : firstEdge ∈ other.removedEdges)
      (source_ne : firstEdge ≠ secondEdge) :
      deletion.edgeMap firstEdge ≠ deletion.edgeMap secondEdge := by
    intro map_eq
    exact source_ne
      (deletion.edgeMap_eq_of_retained_left
        (retained firstEdge first_mem) map_eq)
  have firstLower_ne_firstUpper :
      deletion.edgeMap other.first.lower ≠
        deletion.edgeMap other.first.upper :=
    map_ne other.first_lower_mem other.first_lower_ne_first_upper
  have firstLower_ne_secondLower :
      deletion.edgeMap other.first.lower ≠
        deletion.edgeMap other.second.lower :=
    map_ne other.first_lower_mem other.first_lower_ne_second_lower
  have firstLower_ne_secondUpper :
      deletion.edgeMap other.first.lower ≠
        deletion.edgeMap other.second.upper :=
    map_ne other.first_lower_mem other.first_lower_ne_second_upper
  have firstUpper_ne_secondLower :
      deletion.edgeMap other.first.upper ≠
        deletion.edgeMap other.second.lower :=
    map_ne other.first_upper_mem other.first_upper_ne_second_lower
  have firstUpper_ne_secondUpper :
      deletion.edgeMap other.first.upper ≠
        deletion.edgeMap other.second.upper :=
    map_ne other.first_upper_mem other.first_upper_ne_second_upper
  have secondLower_ne_secondUpper :
      deletion.edgeMap other.second.lower ≠
        deletion.edgeMap other.second.upper :=
    map_ne other.second_lower_mem other.second_lower_ne_second_upper
  exact {
    atom := targetAtom
    isO := (deletion.atomKind_map ⟨other.atom, atom_ne⟩).trans other.isO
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
            source.incidence.EdgeAtAtomOnSide other.atom .bottom sourceEdge := by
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

@[simp]
theorem ODeletionSite.mapOfDisjointDeletion_atom
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    (other.mapOfDisjointDeletion deletion disjoint).atom =
      deletion.atomEquiv
        ⟨other.atom,
          (deletion.site.atom_ne_of_removedEdges_disjoint
            other disjoint).symm⟩ := by
  rfl

@[simp]
theorem ODeletionSite.mapOfDisjointDeletion_first_lower
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    (other.mapOfDisjointDeletion deletion disjoint).first.lower =
      deletion.edgeMap other.first.lower := by
  rfl

@[simp]
theorem ODeletionSite.mapOfDisjointDeletion_first_upper
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    (other.mapOfDisjointDeletion deletion disjoint).first.upper =
      deletion.edgeMap other.first.upper := by
  rfl

@[simp]
theorem ODeletionSite.mapOfDisjointDeletion_second_lower
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    (other.mapOfDisjointDeletion deletion disjoint).second.lower =
      deletion.edgeMap other.second.lower := by
  rfl

@[simp]
theorem ODeletionSite.mapOfDisjointDeletion_second_upper
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    (other.mapOfDisjointDeletion deletion disjoint).second.upper =
      deletion.edgeMap other.second.upper := by
  rfl

theorem ODeletionSite.removedEdges_mapOfDisjointDeletion
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges) :
    (other.mapOfDisjointDeletion deletion disjoint).removedEdges =
      other.removedEdges.image deletion.edgeMap := by
  ext edge
  simp only [ODeletionSite.mem_removedEdges_iff,
    mapOfDisjointDeletion_first_lower,
    mapOfDisjointDeletion_first_upper,
    mapOfDisjointDeletion_second_lower,
    mapOfDisjointDeletion_second_upper,
    Finset.mem_image]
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

end

end Boltzmann.Molecule
