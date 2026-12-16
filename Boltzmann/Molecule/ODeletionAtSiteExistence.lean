module

public import Boltzmann.Molecule.ODeletionEdgeDisjointTargetIso

/-!
# Site-indexed existence boundary for O-deletion

Definition 3.10 describes a deletion at a chosen O-site, but the current
carrier-explicit `ODeletion` relation does not provide a canonical target
constructor. This module isolates the weakest reusable local existence result
needed to supply both second steps of an edge-disjoint peak.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- Both serial edge pairs at a site support the Definition 3.10 splice. This
excludes fixed ends, which `OSpliceEdgeForms` intentionally does not delete. -/
def ODeletionSite.SpliceAdmissible
    {M : RawIncidence} (site : ODeletionSite M) : Prop :=
  (∃ result, OSpliceEdgeForms
    (M.edgeForm site.first.lower) (M.edgeForm site.first.upper) result) ∧
  (∃ result, OSpliceEdgeForms
    (M.edgeForm site.second.lower) (M.edgeForm site.second.upper) result)

/-- Every certified deletion supplies splice admissibility of its site. -/
theorem ODeletion.site_spliceAdmissible
    {source target : MoleculeData} (deletion : ODeletion source target) :
    deletion.site.SpliceAdmissible :=
  ⟨⟨target.incidence.edgeForm deletion.firstReplacement,
      deletion.firstReplacementForm⟩,
    ⟨target.incidence.edgeForm deletion.secondReplacement,
      deletion.secondReplacementForm⟩⟩

/-- Splice admissibility is preserved when an edge-disjoint site is
transported through a certified deletion. -/
theorem ODeletionSite.spliceAdmissible_mapOfDisjointDeletion
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (admissible : other.SpliceAdmissible) :
    (other.mapOfDisjointDeletion deletion disjoint).SpliceAdmissible := by
  have retained (edge : source.incidence.Edge)
      (edge_mem : edge ∈ other.removedEdges) :
      edge ∉ deletion.site.removedEdges := by
    intro deletion_mem
    exact (Finset.disjoint_left.mp disjoint) deletion_mem edge_mem
  have firstLowerForm := deletion.survivingEdgeForm_map
    ⟨other.first.lower, retained other.first.lower other.first_lower_mem⟩
  have firstUpperForm := deletion.survivingEdgeForm_map
    ⟨other.first.upper, retained other.first.upper other.first_upper_mem⟩
  have secondLowerForm := deletion.survivingEdgeForm_map
    ⟨other.second.lower, retained other.second.lower other.second_lower_mem⟩
  have secondUpperForm := deletion.survivingEdgeForm_map
    ⟨other.second.upper, retained other.second.upper other.second_upper_mem⟩
  rcases admissible with ⟨⟨firstResult, firstSplice⟩,
    ⟨secondResult, secondSplice⟩⟩
  constructor
  · refine ⟨firstResult, ?_⟩
    change OSpliceEdgeForms
      (target.incidence.edgeForm (deletion.edgeMap other.first.lower))
      (target.incidence.edgeForm (deletion.edgeMap other.first.upper))
      firstResult
    rw [firstLowerForm, firstUpperForm]
    exact firstSplice
  · refine ⟨secondResult, ?_⟩
    change OSpliceEdgeForms
      (target.incidence.edgeForm (deletion.edgeMap other.second.lower))
      (target.incidence.edgeForm (deletion.edgeMap other.second.upper))
      secondResult
    rw [secondLowerForm, secondUpperForm]
    exact secondSplice

/-- A concrete certified deletion whose site is a prescribed site of the
source. No target comparison or normalization data is stored. -/
structure ODeletionAtSiteResult
    (source : MoleculeData) (site : ODeletionSite source.incidence) where
  target : MoleculeData
  deletion : ODeletion source target
  deletion_site : deletion.site = site

/-- Local existence of one certified deletion at one prescribed site. -/
def ODeletionAtSiteExists
    (source : MoleculeData) (site : ODeletionSite source.incidence) : Prop :=
  Nonempty (ODeletionAtSiteResult source site)

/-- Definition 3.10's site-indexed totality boundary for well-formed molecule
data whose two serial pairs are splice-admissible. Both premises are necessary
for the current carrier-explicit `ODeletion` relation. -/
def ODeletionAtSiteExistenceCriterion : Prop :=
  ∀ (source : MoleculeData) (site : ODeletionSite source.incidence),
    source.WellFormed → site.SpliceAdmissible →
      ODeletionAtSiteExists source site

namespace ODeletionAtSiteResult

/-- The result target is well formed by its deletion certificate. -/
theorem target_wellFormed
    {source : MoleculeData} {site : ODeletionSite source.incidence}
    (result : ODeletionAtSiteResult source site) :
    result.target.WellFormed :=
  result.deletion.targetWellFormed

end ODeletionAtSiteResult

/-- Two local site-indexed existence witnesses are exactly the data needed
for the two second steps of an edge-disjoint peak. -/
theorem ODeletionEdgeDisjointSecondSteps.nonempty_of_atSiteExists
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (deleteSecondExists : ODeletionAtSiteExists firstTarget
      (second.site.mapOfDisjointDeletion first disjoint))
    (deleteFirstExists : ODeletionAtSiteExists secondTarget
      (first.site.mapOfDisjointDeletion second disjoint.symm)) :
    Nonempty (ODeletionEdgeDisjointSecondSteps first second disjoint) := by
  rcases deleteSecondExists with ⟨deleteSecondResult⟩
  rcases deleteFirstExists with ⟨deleteFirstResult⟩
  exact ⟨{
    leftTarget := deleteSecondResult.target
    rightTarget := deleteFirstResult.target
    deleteSecond := deleteSecondResult.deletion
    deleteFirst := deleteFirstResult.deletion
    deleteSecond_site := deleteSecondResult.deletion_site
    deleteFirst_site := deleteFirstResult.deletion_site
  }⟩

/-- A global site-indexed existence criterion automatically supplies both
second steps of every edge-disjoint local peak. -/
theorem ODeletionEdgeDisjointSecondSteps.nonempty_of_atSiteExistenceCriterion
    (existence : ODeletionAtSiteExistenceCriterion)
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges) :
    Nonempty (ODeletionEdgeDisjointSecondSteps first second disjoint) :=
  ODeletionEdgeDisjointSecondSteps.nonempty_of_atSiteExists
    first second disjoint
    (existence firstTarget
      (second.site.mapOfDisjointDeletion first disjoint)
      first.targetWellFormed
      (second.site.spliceAdmissible_mapOfDisjointDeletion
        first disjoint second.site_spliceAdmissible))
    (existence secondTarget
      (first.site.mapOfDisjointDeletion second disjoint.symm)
      second.targetWellFormed
      (first.site.spliceAdmissible_mapOfDisjointDeletion
        second disjoint.symm first.site_spliceAdmissible))

/-- Under site-indexed deletion existence, normalization, and the remaining
overlapping distinct-atom diamonds, the full line-coherent local criterion
follows. The earlier separate disjoint-second-step premise is eliminated. -/
theorem
    oDeletionLineCoherentTerminalDiamondCriterion_of_atSiteExistence
    (normalization : ∀ data : MoleculeData,
      data.WellFormed → Nonempty (AllODeletedCMolecule data))
    (existence : ODeletionAtSiteExistenceCriterion)
    (overlapping_distinct_atoms : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget),
      first.site.atom ≠ second.site.atom →
      ¬ Disjoint first.site.removedEdges second.site.removedEdges →
      Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)) :
    ODeletionLineCoherentTerminalDiamondCriterion :=
  oDeletionLineCoherentTerminalDiamondCriterion_of_edge_disjoint_second_steps
    normalization
    (fun first second disjoint ↦
      ODeletionEdgeDisjointSecondSteps.nonempty_of_atSiteExistenceCriterion
        existence first second disjoint)
    overlapping_distinct_atoms

end

end Boltzmann.Molecule
