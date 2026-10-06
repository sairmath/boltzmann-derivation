module

public import Boltzmann.Molecule.ODeletionDisjointSiteTransport

/-!
# Exact comparison of edge-disjoint double O-deletions

Two certified O-deletions with disjoint removed-edge sets preserve one
another's sites. Given certified second deletions at those transported sites,
this module proves that the two double-deletion targets are exactly
isomorphic as molecule data and constructs a line-coherent terminal diamond
from one terminal completion. It does not assert existence of the second
deletion targets or of normalization.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## Supplied second steps and the composite edge quotient -/

private theorem ODeletion.edgeMap_mem_disjointMappedRemovedEdges_iff
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (edge : source.incidence.Edge) :
    deletion.edgeMap edge ∈
        (other.mapOfDisjointDeletion deletion disjoint).removedEdges ↔
      edge ∈ other.removedEdges := by
  rw [other.removedEdges_mapOfDisjointDeletion deletion disjoint]
  constructor
  · rw [Finset.mem_image]
    rintro ⟨otherEdge, otherEdge_mem, maps_eq⟩
    have otherEdge_retained :
        otherEdge ∉ deletion.site.removedEdges := by
      intro otherEdge_removed
      exact (Finset.disjoint_left.mp disjoint)
        otherEdge_removed otherEdge_mem
    have otherEdge_eq : otherEdge = edge :=
      deletion.edgeMap_eq_of_retained_left otherEdge_retained maps_eq
    simpa only [otherEdge_eq] using otherEdge_mem
  · intro edge_mem
    exact Finset.mem_image.mpr ⟨edge, edge_mem, rfl⟩

/-- The minimal certified second-step data for the two orders of an
edge-disjoint local peak. No common target or comparison is included. -/
structure ODeletionEdgeDisjointSecondSteps
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges) where
  leftTarget : MoleculeData
  rightTarget : MoleculeData
  deleteSecond : ODeletion firstTarget leftTarget
  deleteFirst : ODeletion secondTarget rightTarget
  deleteSecond_site : deleteSecond.site =
    second.site.mapOfDisjointDeletion first disjoint
  deleteFirst_site : deleteFirst.site =
    first.site.mapOfDisjointDeletion second disjoint.symm

/-! ## Exact edge-form commutation -/

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeEdgeForm_eq_first
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge)
    (edge_not_second : edge ∉ second.site.removedEdges) :
    steps.leftTarget.incidence.edgeForm
        (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
      firstTarget.incidence.edgeForm (first.edgeMap edge) := by
  have mapped_retained :
      first.edgeMap edge ∉ steps.deleteSecond.site.removedEdges := by
    rw [steps.deleteSecond_site]
    exact fun mapped_mem ↦ edge_not_second
      ((first.edgeMap_mem_disjointMappedRemovedEdges_iff
        second.site disjoint edge).mp mapped_mem)
  exact steps.deleteSecond.survivingEdgeForm_map
    ⟨first.edgeMap edge, mapped_retained⟩

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeEdgeForm_eq_second
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge)
    (edge_not_first : edge ∉ first.site.removedEdges) :
    steps.rightTarget.incidence.edgeForm
        (steps.deleteFirst.edgeMap (second.edgeMap edge)) =
      secondTarget.incidence.edgeForm (second.edgeMap edge) := by
  have mapped_retained :
      second.edgeMap edge ∉ steps.deleteFirst.site.removedEdges := by
    rw [steps.deleteFirst_site]
    exact fun mapped_mem ↦ edge_not_first
      ((second.edgeMap_mem_disjointMappedRemovedEdges_iff
        first.site disjoint.symm edge).mp mapped_mem)
  exact steps.deleteFirst.survivingEdgeForm_map
    ⟨second.edgeMap edge, mapped_retained⟩

private theorem
    ODeletionEdgeDisjointSecondSteps.deleteFirst_firstReplacementForm_source
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    OSpliceEdgeForms
      (source.incidence.edgeForm first.site.first.lower)
      (source.incidence.edgeForm first.site.first.upper)
      (steps.rightTarget.incidence.edgeForm
        steps.deleteFirst.firstReplacement) := by
  have lower_not_second :
      first.site.first.lower ∉ second.site.removedEdges := by
    intro lower_second
    exact (Finset.disjoint_left.mp disjoint)
      first.site.first_lower_mem lower_second
  have upper_not_second :
      first.site.first.upper ∉ second.site.removedEdges := by
    intro upper_second
    exact (Finset.disjoint_left.mp disjoint)
      first.site.first_upper_mem upper_second
  have lower_form := second.survivingEdgeForm_map
    ⟨first.site.first.lower, lower_not_second⟩
  have upper_form := second.survivingEdgeForm_map
    ⟨first.site.first.upper, upper_not_second⟩
  have splice := steps.deleteFirst.firstReplacementForm
  rw [steps.deleteFirst_site,
    ODeletionSite.mapOfDisjointDeletion_first_lower,
    ODeletionSite.mapOfDisjointDeletion_first_upper,
    lower_form, upper_form] at splice
  exact splice

private theorem
    ODeletionEdgeDisjointSecondSteps.deleteFirst_secondReplacementForm_source
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    OSpliceEdgeForms
      (source.incidence.edgeForm first.site.second.lower)
      (source.incidence.edgeForm first.site.second.upper)
      (steps.rightTarget.incidence.edgeForm
        steps.deleteFirst.secondReplacement) := by
  have lower_not_second :
      first.site.second.lower ∉ second.site.removedEdges := by
    intro lower_second
    exact (Finset.disjoint_left.mp disjoint)
      first.site.second_lower_mem lower_second
  have upper_not_second :
      first.site.second.upper ∉ second.site.removedEdges := by
    intro upper_second
    exact (Finset.disjoint_left.mp disjoint)
      first.site.second_upper_mem upper_second
  have lower_form := second.survivingEdgeForm_map
    ⟨first.site.second.lower, lower_not_second⟩
  have upper_form := second.survivingEdgeForm_map
    ⟨first.site.second.upper, upper_not_second⟩
  have splice := steps.deleteFirst.secondReplacementForm
  rw [steps.deleteFirst_site,
    ODeletionSite.mapOfDisjointDeletion_second_lower,
    ODeletionSite.mapOfDisjointDeletion_second_upper,
    lower_form, upper_form] at splice
  exact splice

private theorem
    ODeletionEdgeDisjointSecondSteps.deleteSecond_firstReplacementForm_source
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    OSpliceEdgeForms
      (source.incidence.edgeForm second.site.first.lower)
      (source.incidence.edgeForm second.site.first.upper)
      (steps.leftTarget.incidence.edgeForm
        steps.deleteSecond.firstReplacement) := by
  have lower_not_first :
      second.site.first.lower ∉ first.site.removedEdges := by
    intro lower_first
    exact (Finset.disjoint_left.mp disjoint)
      lower_first second.site.first_lower_mem
  have upper_not_first :
      second.site.first.upper ∉ first.site.removedEdges := by
    intro upper_first
    exact (Finset.disjoint_left.mp disjoint)
      upper_first second.site.first_upper_mem
  have lower_form := first.survivingEdgeForm_map
    ⟨second.site.first.lower, lower_not_first⟩
  have upper_form := first.survivingEdgeForm_map
    ⟨second.site.first.upper, upper_not_first⟩
  have splice := steps.deleteSecond.firstReplacementForm
  rw [steps.deleteSecond_site,
    ODeletionSite.mapOfDisjointDeletion_first_lower,
    ODeletionSite.mapOfDisjointDeletion_first_upper,
    lower_form, upper_form] at splice
  exact splice

private theorem
    ODeletionEdgeDisjointSecondSteps.deleteSecond_secondReplacementForm_source
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    OSpliceEdgeForms
      (source.incidence.edgeForm second.site.second.lower)
      (source.incidence.edgeForm second.site.second.upper)
      (steps.leftTarget.incidence.edgeForm
        steps.deleteSecond.secondReplacement) := by
  have lower_not_first :
      second.site.second.lower ∉ first.site.removedEdges := by
    intro lower_first
    exact (Finset.disjoint_left.mp disjoint)
      lower_first second.site.second_lower_mem
  have upper_not_first :
      second.site.second.upper ∉ first.site.removedEdges := by
    intro upper_first
    exact (Finset.disjoint_left.mp disjoint)
      upper_first second.site.second_upper_mem
  have lower_form := first.survivingEdgeForm_map
    ⟨second.site.second.lower, lower_not_first⟩
  have upper_form := first.survivingEdgeForm_map
    ⟨second.site.second.upper, upper_not_first⟩
  have splice := steps.deleteSecond.secondReplacementForm
  rw [steps.deleteSecond_site,
    ODeletionSite.mapOfDisjointDeletion_second_lower,
    ODeletionSite.mapOfDisjointDeletion_second_upper,
    lower_form, upper_form] at splice
  exact splice

/-- Edge forms commute exactly around an edge-disjoint two-deletion peak.
This does not assume any prior comparison of the final targets. -/
theorem ODeletionEdgeDisjointSecondSteps.compositeEdgeForm_eq
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge) :
    steps.leftTarget.incidence.edgeForm
        (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
      steps.rightTarget.incidence.edgeForm
        (steps.deleteFirst.edgeMap (second.edgeMap edge)) := by
  by_cases first_removed : edge ∈ first.site.removedEdges
  · have not_second : edge ∉ second.site.removedEdges := by
      intro second_removed
      exact (Finset.disjoint_left.mp disjoint) first_removed second_removed
    rw [ODeletionSite.mem_removedEdges_iff] at first_removed
    rcases first_removed with h | h | h | h
    · calc
        steps.leftTarget.incidence.edgeForm
              (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
            firstTarget.incidence.edgeForm (first.edgeMap edge) :=
          steps.leftCompositeEdgeForm_eq_first first second disjoint
            edge not_second
        _ = firstTarget.incidence.edgeForm first.firstReplacement := by
          rw [h, first.edgeMap_first_lower]
        _ = steps.rightTarget.incidence.edgeForm
              steps.deleteFirst.firstReplacement :=
          first.firstReplacementForm.result_unique
            (steps.deleteFirst_firstReplacementForm_source
              first second disjoint)
        _ = steps.rightTarget.incidence.edgeForm
              (steps.deleteFirst.edgeMap (second.edgeMap edge)) := by
          rw [h,
            ← ODeletionSite.mapOfDisjointDeletion_first_lower
              second first.site disjoint.symm,
            ← steps.deleteFirst_site,
            steps.deleteFirst.edgeMap_first_lower]
    · calc
        steps.leftTarget.incidence.edgeForm
              (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
            firstTarget.incidence.edgeForm (first.edgeMap edge) :=
          steps.leftCompositeEdgeForm_eq_first first second disjoint
            edge not_second
        _ = firstTarget.incidence.edgeForm first.firstReplacement := by
          rw [h, first.edgeMap_first_upper]
        _ = steps.rightTarget.incidence.edgeForm
              steps.deleteFirst.firstReplacement :=
          first.firstReplacementForm.result_unique
            (steps.deleteFirst_firstReplacementForm_source
              first second disjoint)
        _ = steps.rightTarget.incidence.edgeForm
              (steps.deleteFirst.edgeMap (second.edgeMap edge)) := by
          rw [h,
            ← ODeletionSite.mapOfDisjointDeletion_first_upper
              second first.site disjoint.symm,
            ← steps.deleteFirst_site,
            steps.deleteFirst.edgeMap_first_upper]
    · calc
        steps.leftTarget.incidence.edgeForm
              (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
            firstTarget.incidence.edgeForm (first.edgeMap edge) :=
          steps.leftCompositeEdgeForm_eq_first first second disjoint
            edge not_second
        _ = firstTarget.incidence.edgeForm first.secondReplacement := by
          rw [h, first.edgeMap_second_lower]
        _ = steps.rightTarget.incidence.edgeForm
              steps.deleteFirst.secondReplacement :=
          first.secondReplacementForm.result_unique
            (steps.deleteFirst_secondReplacementForm_source
              first second disjoint)
        _ = steps.rightTarget.incidence.edgeForm
              (steps.deleteFirst.edgeMap (second.edgeMap edge)) := by
          rw [h,
            ← ODeletionSite.mapOfDisjointDeletion_second_lower
              second first.site disjoint.symm,
            ← steps.deleteFirst_site,
            steps.deleteFirst.edgeMap_second_lower]
    · calc
        steps.leftTarget.incidence.edgeForm
              (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
            firstTarget.incidence.edgeForm (first.edgeMap edge) :=
          steps.leftCompositeEdgeForm_eq_first first second disjoint
            edge not_second
        _ = firstTarget.incidence.edgeForm first.secondReplacement := by
          rw [h, first.edgeMap_second_upper]
        _ = steps.rightTarget.incidence.edgeForm
              steps.deleteFirst.secondReplacement :=
          first.secondReplacementForm.result_unique
            (steps.deleteFirst_secondReplacementForm_source
              first second disjoint)
        _ = steps.rightTarget.incidence.edgeForm
              (steps.deleteFirst.edgeMap (second.edgeMap edge)) := by
          rw [h,
            ← ODeletionSite.mapOfDisjointDeletion_second_upper
              second first.site disjoint.symm,
            ← steps.deleteFirst_site,
            steps.deleteFirst.edgeMap_second_upper]
  · by_cases second_removed : edge ∈ second.site.removedEdges
    · rw [ODeletionSite.mem_removedEdges_iff] at second_removed
      rcases second_removed with h | h | h | h
      · calc
          steps.leftTarget.incidence.edgeForm
                (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
              steps.leftTarget.incidence.edgeForm
                steps.deleteSecond.firstReplacement := by
            rw [h,
              ← ODeletionSite.mapOfDisjointDeletion_first_lower
                first second.site disjoint,
              ← steps.deleteSecond_site,
              steps.deleteSecond.edgeMap_first_lower]
          _ = secondTarget.incidence.edgeForm second.firstReplacement :=
            (steps.deleteSecond_firstReplacementForm_source
              first second disjoint).result_unique
                second.firstReplacementForm
          _ = secondTarget.incidence.edgeForm (second.edgeMap edge) := by
            rw [h, second.edgeMap_first_lower]
          _ = steps.rightTarget.incidence.edgeForm
                (steps.deleteFirst.edgeMap (second.edgeMap edge)) :=
            (steps.rightCompositeEdgeForm_eq_second first second disjoint
              edge first_removed).symm
      · calc
          steps.leftTarget.incidence.edgeForm
                (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
              steps.leftTarget.incidence.edgeForm
                steps.deleteSecond.firstReplacement := by
            rw [h,
              ← ODeletionSite.mapOfDisjointDeletion_first_upper
                first second.site disjoint,
              ← steps.deleteSecond_site,
              steps.deleteSecond.edgeMap_first_upper]
          _ = secondTarget.incidence.edgeForm second.firstReplacement :=
            (steps.deleteSecond_firstReplacementForm_source
              first second disjoint).result_unique
                second.firstReplacementForm
          _ = secondTarget.incidence.edgeForm (second.edgeMap edge) := by
            rw [h, second.edgeMap_first_upper]
          _ = steps.rightTarget.incidence.edgeForm
                (steps.deleteFirst.edgeMap (second.edgeMap edge)) :=
            (steps.rightCompositeEdgeForm_eq_second first second disjoint
              edge first_removed).symm
      · calc
          steps.leftTarget.incidence.edgeForm
                (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
              steps.leftTarget.incidence.edgeForm
                steps.deleteSecond.secondReplacement := by
            rw [h,
              ← ODeletionSite.mapOfDisjointDeletion_second_lower
                first second.site disjoint,
              ← steps.deleteSecond_site,
              steps.deleteSecond.edgeMap_second_lower]
          _ = secondTarget.incidence.edgeForm second.secondReplacement :=
            (steps.deleteSecond_secondReplacementForm_source
              first second disjoint).result_unique
                second.secondReplacementForm
          _ = secondTarget.incidence.edgeForm (second.edgeMap edge) := by
            rw [h, second.edgeMap_second_lower]
          _ = steps.rightTarget.incidence.edgeForm
                (steps.deleteFirst.edgeMap (second.edgeMap edge)) :=
            (steps.rightCompositeEdgeForm_eq_second first second disjoint
              edge first_removed).symm
      · calc
          steps.leftTarget.incidence.edgeForm
                (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
              steps.leftTarget.incidence.edgeForm
                steps.deleteSecond.secondReplacement := by
            rw [h,
              ← ODeletionSite.mapOfDisjointDeletion_second_upper
                first second.site disjoint,
              ← steps.deleteSecond_site,
              steps.deleteSecond.edgeMap_second_upper]
          _ = secondTarget.incidence.edgeForm second.secondReplacement :=
            (steps.deleteSecond_secondReplacementForm_source
              first second disjoint).result_unique
                second.secondReplacementForm
          _ = secondTarget.incidence.edgeForm (second.edgeMap edge) := by
            rw [h, second.edgeMap_second_upper]
          _ = steps.rightTarget.incidence.edgeForm
                (steps.deleteFirst.edgeMap (second.edgeMap edge)) :=
            (steps.rightCompositeEdgeForm_eq_second first second disjoint
              edge first_removed).symm
    · calc
        steps.leftTarget.incidence.edgeForm
              (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
            firstTarget.incidence.edgeForm (first.edgeMap edge) :=
          steps.leftCompositeEdgeForm_eq_first first second disjoint
            edge second_removed
        _ = source.incidence.edgeForm edge :=
          first.survivingEdgeForm_map ⟨edge, first_removed⟩
        _ = secondTarget.incidence.edgeForm (second.edgeMap edge) :=
          (second.survivingEdgeForm_map ⟨edge, second_removed⟩).symm
        _ = steps.rightTarget.incidence.edgeForm
              (steps.deleteFirst.edgeMap (second.edgeMap edge)) :=
          (steps.rightCompositeEdgeForm_eq_second first second disjoint
            edge first_removed).symm

private theorem ODeletion.edgeMap_mem_disjointMappedFirstEdges_iff
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (edge : source.incidence.Edge) :
    deletion.edgeMap edge ∈
        (other.mapOfDisjointDeletion deletion disjoint).first.edges ↔
      edge ∈ other.first.edges := by
  have lower_retained :
      other.first.lower ∉ deletion.site.removedEdges := by
    intro lower_mem
    exact (Finset.disjoint_left.mp disjoint) lower_mem other.first_lower_mem
  have upper_retained :
      other.first.upper ∉ deletion.site.removedEdges := by
    intro upper_mem
    exact (Finset.disjoint_left.mp disjoint) upper_mem other.first_upper_mem
  simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton,
    ODeletionSite.mapOfDisjointDeletion_first_lower,
    ODeletionSite.mapOfDisjointDeletion_first_upper]
  constructor
  · rintro (edge_eq | edge_eq)
    · exact Or.inl
        (deletion.edgeMap_eq_of_retained_left lower_retained edge_eq.symm).symm
    · exact Or.inr
        (deletion.edgeMap_eq_of_retained_left upper_retained edge_eq.symm).symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ODeletion.edgeMap_mem_disjointMappedSecondEdges_iff
    {source target : MoleculeData}
    (deletion : ODeletion source target)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (edge : source.incidence.Edge) :
    deletion.edgeMap edge ∈
        (other.mapOfDisjointDeletion deletion disjoint).second.edges ↔
      edge ∈ other.second.edges := by
  have lower_retained :
      other.second.lower ∉ deletion.site.removedEdges := by
    intro lower_mem
    exact (Finset.disjoint_left.mp disjoint) lower_mem other.second_lower_mem
  have upper_retained :
      other.second.upper ∉ deletion.site.removedEdges := by
    intro upper_mem
    exact (Finset.disjoint_left.mp disjoint) upper_mem other.second_upper_mem
  simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton,
    ODeletionSite.mapOfDisjointDeletion_second_lower,
    ODeletionSite.mapOfDisjointDeletion_second_upper]
  constructor
  · rintro (edge_eq | edge_eq)
    · exact Or.inl
        (deletion.edgeMap_eq_of_retained_left lower_retained edge_eq.symm).symm
    · exact Or.inr
        (deletion.edgeMap_eq_of_retained_left upper_retained edge_eq.symm).symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ODeletionEdgeDisjointSecondSteps.compositeEdgeMap_sameKernel
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (left right : source.incidence.Edge) :
    steps.deleteSecond.edgeMap (first.edgeMap left) =
          steps.deleteSecond.edgeMap (first.edgeMap right) ↔
      steps.deleteFirst.edgeMap (second.edgeMap left) =
          steps.deleteFirst.edgeMap (second.edgeMap right) := by
  rw [steps.deleteSecond.edgeMap_eq_iff, steps.deleteFirst.edgeMap_eq_iff]
  rw [steps.deleteSecond_site, steps.deleteFirst_site]
  rw [first.edgeMap_mem_disjointMappedFirstEdges_iff second.site disjoint,
    first.edgeMap_mem_disjointMappedFirstEdges_iff second.site disjoint,
    first.edgeMap_mem_disjointMappedSecondEdges_iff second.site disjoint,
    first.edgeMap_mem_disjointMappedSecondEdges_iff second.site disjoint,
    second.edgeMap_mem_disjointMappedFirstEdges_iff first.site disjoint.symm,
    second.edgeMap_mem_disjointMappedFirstEdges_iff first.site disjoint.symm,
    second.edgeMap_mem_disjointMappedSecondEdges_iff first.site disjoint.symm,
    second.edgeMap_mem_disjointMappedSecondEdges_iff first.site disjoint.symm,
    first.edgeMap_eq_iff, second.edgeMap_eq_iff]
  aesop

/-! ## Composite retained atom carriers -/

private abbrev RetainedDisjointDeletionAtom
    {M : RawIncidence} (first second : ODeletionSite M) :=
  {atom : M.Atom // atom ≠ first.atom ∧ atom ≠ second.atom}

private def retainedDisjointDeletionAtomSwap
    {M : RawIncidence} (first second : ODeletionSite M) :
    RetainedDisjointDeletionAtom first second ≃
      RetainedDisjointDeletionAtom second first where
  toFun atom := ⟨atom.1, atom.2.2, atom.2.1⟩
  invFun atom := ⟨atom.1, atom.2.2, atom.2.1⟩
  left_inv atom := by apply Subtype.ext; rfl
  right_inv atom := by apply Subtype.ext; rfl

private theorem disjointSecondStep_site_atom
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDisjointDeletion deletion disjoint) :
    next.site.atom = deletion.atomEquiv
      ⟨other.atom,
        (deletion.site.atom_ne_of_removedEdges_disjoint
          other disjoint).symm⟩ := by
  rw [site_eq, ODeletionSite.mapOfDisjointDeletion_atom]

private def retainedAtomForDisjointSecondStep
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDisjointDeletion deletion disjoint)
    (atom : RetainedDisjointDeletionAtom deletion.site other) :
    RetainedODeletionAtom next.site := ⟨
  deletion.atomEquiv ⟨atom.1, atom.2.1⟩, by
    intro mapped_eq
    apply atom.2.2
    have image_eq :
        deletion.atomEquiv ⟨atom.1, atom.2.1⟩ =
          deletion.atomEquiv
            ⟨other.atom,
              (deletion.site.atom_ne_of_removedEdges_disjoint
                other disjoint).symm⟩ :=
      mapped_eq.trans
        (disjointSecondStep_site_atom deletion other disjoint next site_eq)
    exact congrArg Subtype.val (deletion.atomEquiv.injective image_eq)⟩

@[simp]
private theorem retainedAtomForDisjointSecondStep_val
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDisjointDeletion deletion disjoint)
    (atom : RetainedDisjointDeletionAtom deletion.site other) :
    (retainedAtomForDisjointSecondStep deletion other disjoint next site_eq
      atom).1 = deletion.atomEquiv ⟨atom.1, atom.2.1⟩ :=
  rfl

private def compositeAtomEquivOfDisjointSecondStep
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDisjointDeletion deletion disjoint) :
    RetainedDisjointDeletionAtom deletion.site other ≃
      target.incidence.Atom where
  toFun atom := next.atomEquiv
    (retainedAtomForDisjointSecondStep deletion other disjoint next site_eq atom)
  invFun targetAtom := by
    let middleAtom : RetainedODeletionAtom next.site :=
      next.atomEquiv.symm targetAtom
    let sourceAtom : RetainedODeletionAtom deletion.site :=
      deletion.atomEquiv.symm middleAtom.1
    refine ⟨sourceAtom.1, sourceAtom.2, ?_⟩
    intro source_eq
    apply middleAtom.2
    calc
      middleAtom.1 = deletion.atomEquiv sourceAtom := by
        exact (deletion.atomEquiv.apply_symm_apply middleAtom.1).symm
      _ = deletion.atomEquiv
          ⟨other.atom,
            (deletion.site.atom_ne_of_removedEdges_disjoint
              other disjoint).symm⟩ := by
        apply congrArg deletion.atomEquiv
        exact Subtype.ext source_eq
      _ = next.site.atom :=
        (disjointSecondStep_site_atom deletion other disjoint next site_eq).symm
  left_inv atom := by
    apply Subtype.ext
    simp
  right_inv targetAtom := by
    apply next.atomEquiv.symm.injective
    simp [retainedAtomForDisjointSecondStep]

private def ODeletionEdgeDisjointSecondSteps.leftCompositeAtomEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    RetainedDisjointDeletionAtom first.site second.site ≃
      steps.leftTarget.incidence.Atom :=
  compositeAtomEquivOfDisjointSecondStep first second.site disjoint
    steps.deleteSecond steps.deleteSecond_site

private def ODeletionEdgeDisjointSecondSteps.rightCompositeAtomEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    RetainedDisjointDeletionAtom first.site second.site ≃
      steps.rightTarget.incidence.Atom :=
  (retainedDisjointDeletionAtomSwap first.site second.site).trans
    (compositeAtomEquivOfDisjointSecondStep second first.site disjoint.symm
      steps.deleteFirst steps.deleteFirst_site)

/-! ## Composite retained port carriers -/

private abbrev RetainedDisjointDeletionPort
    {M : RawIncidence} (first second : ODeletionSite M) :=
  {port : M.Port //
    M.portAtom port ≠ first.atom ∧ M.portAtom port ≠ second.atom}

private def retainedDisjointDeletionPortSwap
    {M : RawIncidence} (first second : ODeletionSite M) :
    RetainedDisjointDeletionPort first second ≃
      RetainedDisjointDeletionPort second first where
  toFun port := ⟨port.1, port.2.2, port.2.1⟩
  invFun port := ⟨port.1, port.2.2, port.2.1⟩
  left_inv port := by apply Subtype.ext; rfl
  right_inv port := by apply Subtype.ext; rfl

private def compositePortEquivOfDisjointSecondStep
    {source middle target : MoleculeData}
    (deletion : ODeletion source middle)
    (other : ODeletionSite source.incidence)
    (disjoint : Disjoint deletion.site.removedEdges other.removedEdges)
    (next : ODeletion middle target)
    (site_eq : next.site =
      other.mapOfDisjointDeletion deletion disjoint) :
    RetainedDisjointDeletionPort deletion.site other ≃
      target.incidence.Port where
  toFun port := by
    let sourcePort : RetainedODeletionPort deletion.site :=
      ⟨port.1, port.2.1⟩
    let middlePort := deletion.portEquiv sourcePort
    exact next.portEquiv ⟨middlePort, by
      intro mapped_eq
      apply port.2.2
      have image_eq :
          deletion.atomEquiv
              ⟨source.incidence.portAtom port.1, port.2.1⟩ =
            deletion.atomEquiv
              ⟨other.atom,
                (deletion.site.atom_ne_of_removedEdges_disjoint
                  other disjoint).symm⟩ :=
        (deletion.portAtom_map sourcePort).symm.trans
          (mapped_eq.trans
            (disjointSecondStep_site_atom deletion other disjoint next site_eq))
      exact congrArg Subtype.val (deletion.atomEquiv.injective image_eq)⟩
  invFun targetPort := by
    let middlePort : RetainedODeletionPort next.site :=
      next.portEquiv.symm targetPort
    let sourcePort : RetainedODeletionPort deletion.site :=
      deletion.portEquiv.symm middlePort.1
    refine ⟨sourcePort.1, sourcePort.2, ?_⟩
    intro sourceAtom_eq
    apply middlePort.2
    calc
      middle.incidence.portAtom middlePort.1 =
          middle.incidence.portAtom (deletion.portEquiv sourcePort) := by
        rw [deletion.portEquiv.apply_symm_apply]
      _ = deletion.atomEquiv
          ⟨source.incidence.portAtom sourcePort.1, sourcePort.2⟩ :=
        deletion.portAtom_map sourcePort
      _ = deletion.atomEquiv
          ⟨other.atom,
            (deletion.site.atom_ne_of_removedEdges_disjoint
              other disjoint).symm⟩ := by
        apply congrArg deletion.atomEquiv
        exact Subtype.ext sourceAtom_eq
      _ = next.site.atom :=
        (disjointSecondStep_site_atom deletion other disjoint next site_eq).symm
  left_inv port := by
    apply Subtype.ext
    simp
  right_inv targetPort := by
    simp

private def ODeletionEdgeDisjointSecondSteps.leftCompositePortEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    RetainedDisjointDeletionPort first.site second.site ≃
      steps.leftTarget.incidence.Port :=
  compositePortEquivOfDisjointSecondStep first second.site disjoint
    steps.deleteSecond steps.deleteSecond_site

private def ODeletionEdgeDisjointSecondSteps.rightCompositePortEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    RetainedDisjointDeletionPort first.site second.site ≃
      steps.rightTarget.incidence.Port :=
  (retainedDisjointDeletionPortSwap first.site second.site).trans
    (compositePortEquivOfDisjointSecondStep second first.site disjoint.symm
      steps.deleteFirst steps.deleteFirst_site)

/-! ## Composite edge quotient and carrier comparison -/

private noncomputable def quotientEquivOfSurjectiveMapsWithSameKernel
    {source firstTarget secondTarget : Type}
    (first : source → firstTarget) (second : source → secondTarget)
    (first_surjective : Function.Surjective first)
    (second_surjective : Function.Surjective second)
    (same_kernel : ∀ left right,
      first left = first right ↔ second left = second right) :
    firstTarget ≃ secondTarget := by
  classical
  let preimage : firstTarget → source := fun target ↦
    Classical.choose (first_surjective target)
  have preimage_spec : ∀ target, first (preimage target) = target :=
    fun target ↦ Classical.choose_spec (first_surjective target)
  refine Equiv.ofBijective (fun target ↦ second (preimage target)) ⟨?_, ?_⟩
  · intro left right equality
    have sourceEquality :
        first (preimage left) = first (preimage right) :=
      (same_kernel (preimage left) (preimage right)).mpr equality
    simpa only [preimage_spec] using sourceEquality
  · intro target
    rcases second_surjective target with ⟨sourceValue, rfl⟩
    refine ⟨first sourceValue, ?_⟩
    exact (same_kernel (preimage (first sourceValue)) sourceValue).mp
      (preimage_spec (first sourceValue))

private theorem quotientEquivOfSurjectiveMapsWithSameKernel_map
    {source firstTarget secondTarget : Type}
    (first : source → firstTarget) (second : source → secondTarget)
    (first_surjective : Function.Surjective first)
    (second_surjective : Function.Surjective second)
    (same_kernel : ∀ left right,
      first left = first right ↔ second left = second right)
    (value : source) :
    quotientEquivOfSurjectiveMapsWithSameKernel first second
        first_surjective second_surjective same_kernel (first value) =
      second value := by
  classical
  change second (Classical.choose (first_surjective (first value))) =
    second value
  exact (same_kernel
    (Classical.choose (first_surjective (first value))) value).mp
      (Classical.choose_spec (first_surjective (first value)))

private def ODeletionEdgeDisjointSecondSteps.leftCompositeEdgeMap
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    source.incidence.Edge → steps.leftTarget.incidence.Edge :=
  fun edge ↦ steps.deleteSecond.edgeMap (first.edgeMap edge)

private def ODeletionEdgeDisjointSecondSteps.rightCompositeEdgeMap
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    source.incidence.Edge → steps.rightTarget.incidence.Edge :=
  fun edge ↦ steps.deleteFirst.edgeMap (second.edgeMap edge)

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeEdgeMap_surjective
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    Function.Surjective (steps.leftCompositeEdgeMap first second disjoint) :=
  steps.deleteSecond.edgeMap_surjective.comp first.edgeMap_surjective

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeEdgeMap_surjective
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    Function.Surjective (steps.rightCompositeEdgeMap first second disjoint) :=
  steps.deleteFirst.edgeMap_surjective.comp second.edgeMap_surjective

private noncomputable def ODeletionEdgeDisjointSecondSteps.finalEdgeEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    steps.leftTarget.incidence.Edge ≃ steps.rightTarget.incidence.Edge :=
  quotientEquivOfSurjectiveMapsWithSameKernel
    (steps.leftCompositeEdgeMap first second disjoint)
    (steps.rightCompositeEdgeMap first second disjoint)
    (steps.leftCompositeEdgeMap_surjective first second disjoint)
    (steps.rightCompositeEdgeMap_surjective first second disjoint)
    (steps.compositeEdgeMap_sameKernel first second disjoint)

@[simp]
private theorem ODeletionEdgeDisjointSecondSteps.finalEdgeEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge) :
    steps.finalEdgeEquiv first second disjoint
        (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
      steps.deleteFirst.edgeMap (second.edgeMap edge) :=
  quotientEquivOfSurjectiveMapsWithSameKernel_map
    (steps.leftCompositeEdgeMap first second disjoint)
    (steps.rightCompositeEdgeMap first second disjoint)
    (steps.leftCompositeEdgeMap_surjective first second disjoint)
    (steps.rightCompositeEdgeMap_surjective first second disjoint)
    (steps.compositeEdgeMap_sameKernel first second disjoint) edge

private def ODeletionEdgeDisjointSecondSteps.finalAtomEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    steps.leftTarget.incidence.Atom ≃ steps.rightTarget.incidence.Atom :=
  (steps.leftCompositeAtomEquiv first second disjoint).symm.trans
    (steps.rightCompositeAtomEquiv first second disjoint)

private def ODeletionEdgeDisjointSecondSteps.finalPortEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    steps.leftTarget.incidence.Port ≃ steps.rightTarget.incidence.Port :=
  (steps.leftCompositePortEquiv first second disjoint).symm.trans
    (steps.rightCompositePortEquiv first second disjoint)

@[simp]
private theorem ODeletionEdgeDisjointSecondSteps.finalAtomEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (atom : RetainedDisjointDeletionAtom first.site second.site) :
    steps.finalAtomEquiv first second disjoint
        (steps.leftCompositeAtomEquiv first second disjoint atom) =
      steps.rightCompositeAtomEquiv first second disjoint atom := by
  simp [ODeletionEdgeDisjointSecondSteps.finalAtomEquiv]

@[simp]
private theorem ODeletionEdgeDisjointSecondSteps.finalPortEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.finalPortEquiv first second disjoint
        (steps.leftCompositePortEquiv first second disjoint port) =
      steps.rightCompositePortEquiv first second disjoint port := by
  simp [ODeletionEdgeDisjointSecondSteps.finalPortEquiv]

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeAtomKind_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (atom : RetainedDisjointDeletionAtom first.site second.site) :
    steps.leftTarget.incidence.atomKind
        (steps.leftCompositeAtomEquiv first second disjoint atom) =
      source.incidence.atomKind atom.1 := by
  change steps.leftTarget.incidence.atomKind
      (steps.deleteSecond.atomEquiv ⟨
        first.atomEquiv ⟨atom.1, atom.2.1⟩, _⟩) = _
  rw [steps.deleteSecond.atomKind_map, first.atomKind_map]

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeAtomKind_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (atom : RetainedDisjointDeletionAtom first.site second.site) :
    steps.rightTarget.incidence.atomKind
        (steps.rightCompositeAtomEquiv first second disjoint atom) =
      source.incidence.atomKind atom.1 := by
  change steps.rightTarget.incidence.atomKind
      (steps.deleteFirst.atomEquiv ⟨
        second.atomEquiv ⟨atom.1, atom.2.2⟩, _⟩) = _
  rw [steps.deleteFirst.atomKind_map, second.atomKind_map]

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositePortAtom_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.leftTarget.incidence.portAtom
        (steps.leftCompositePortEquiv first second disjoint port) =
      steps.leftCompositeAtomEquiv first second disjoint
        ⟨source.incidence.portAtom port.1, port.2⟩ := by
  change steps.leftTarget.incidence.portAtom
      (steps.deleteSecond.portEquiv ⟨
        first.portEquiv ⟨port.1, port.2.1⟩, _⟩) = _
  rw [steps.deleteSecond.portAtom_map]
  apply congrArg steps.deleteSecond.atomEquiv
  apply Subtype.ext
  exact first.portAtom_map ⟨port.1, port.2.1⟩

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositePortAtom_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.rightTarget.incidence.portAtom
        (steps.rightCompositePortEquiv first second disjoint port) =
      steps.rightCompositeAtomEquiv first second disjoint
        ⟨source.incidence.portAtom port.1, port.2⟩ := by
  change steps.rightTarget.incidence.portAtom
      (steps.deleteFirst.portEquiv ⟨
        second.portEquiv ⟨port.1, port.2.2⟩, _⟩) = _
  rw [steps.deleteFirst.portAtom_map]
  apply congrArg steps.deleteFirst.atomEquiv
  apply Subtype.ext
  exact second.portAtom_map ⟨port.1, port.2.2⟩

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositePortEdge_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.leftTarget.incidence.portEdge
        (steps.leftCompositePortEquiv first second disjoint port) =
      steps.deleteSecond.edgeMap
        (first.edgeMap (source.incidence.portEdge port.1)) := by
  change steps.leftTarget.incidence.portEdge
      (steps.deleteSecond.portEquiv ⟨
        first.portEquiv ⟨port.1, port.2.1⟩, _⟩) = _
  rw [steps.deleteSecond.portEdge_map, first.portEdge_map]

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositePortEdge_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.rightTarget.incidence.portEdge
        (steps.rightCompositePortEquiv first second disjoint port) =
      steps.deleteFirst.edgeMap
        (second.edgeMap (source.incidence.portEdge port.1)) := by
  change steps.rightTarget.incidence.portEdge
      (steps.deleteFirst.portEquiv ⟨
        second.portEquiv ⟨port.1, port.2.2⟩, _⟩) = _
  rw [steps.deleteFirst.portEdge_map, second.portEdge_map]

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositePortSide_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.leftTarget.incidence.portSide
        (steps.leftCompositePortEquiv first second disjoint port) =
      source.incidence.portSide port.1 := by
  change steps.leftTarget.incidence.portSide
      (steps.deleteSecond.portEquiv ⟨
        first.portEquiv ⟨port.1, port.2.1⟩, _⟩) = _
  rw [steps.deleteSecond.portSide_map, first.portSide_map]

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositePortSide_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (port : RetainedDisjointDeletionPort first.site second.site) :
    steps.rightTarget.incidence.portSide
        (steps.rightCompositePortEquiv first second disjoint port) =
      source.incidence.portSide port.1 := by
  change steps.rightTarget.incidence.portSide
      (steps.deleteFirst.portEquiv ⟨
        second.portEquiv ⟨port.1, port.2.2⟩, _⟩) = _
  rw [steps.deleteFirst.portSide_map, second.portSide_map]

private def ODeletionEdgeDisjointSecondSteps.finalLineEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    steps.leftTarget.incidence.Line ≃ steps.rightTarget.incidence.Line :=
  (first.lineEquiv.trans steps.deleteSecond.lineEquiv).symm.trans
    (second.lineEquiv.trans steps.deleteFirst.lineEquiv)

private def ODeletionEdgeDisjointSecondSteps.finalLinkEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    steps.leftTarget.incidence.Link ≃ steps.rightTarget.incidence.Link :=
  (first.linkEquiv.trans steps.deleteSecond.linkEquiv).symm.trans
    (second.linkEquiv.trans steps.deleteFirst.linkEquiv)

@[simp]
private theorem ODeletionEdgeDisjointSecondSteps.finalLineEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (line : source.incidence.Line) :
    steps.finalLineEquiv first second disjoint
        (steps.deleteSecond.lineEquiv (first.lineEquiv line)) =
      steps.deleteFirst.lineEquiv (second.lineEquiv line) := by
  simp [ODeletionEdgeDisjointSecondSteps.finalLineEquiv]

@[simp]
private theorem ODeletionEdgeDisjointSecondSteps.finalLinkEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (link : source.incidence.Link) :
    steps.finalLinkEquiv first second disjoint
        (steps.deleteSecond.linkEquiv (first.linkEquiv link)) =
      steps.deleteFirst.linkEquiv (second.linkEquiv link) := by
  simp [ODeletionEdgeDisjointSecondSteps.finalLinkEquiv]

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeLineOfEdge_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge) :
    steps.leftTarget.incidence.lineOfEdge
        (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
      steps.deleteSecond.lineEquiv
        (first.lineEquiv (source.incidence.lineOfEdge edge)) := by
  rw [steps.deleteSecond.lineOfEdge_map, first.lineOfEdge_map]

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeLineOfEdge_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge) :
    steps.rightTarget.incidence.lineOfEdge
        (steps.deleteFirst.edgeMap (second.edgeMap edge)) =
      steps.deleteFirst.lineEquiv
        (second.lineEquiv (source.incidence.lineOfEdge edge)) := by
  rw [steps.deleteFirst.lineOfEdge_map, second.lineOfEdge_map]

/-! ## Composite layer maps -/

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeAtomLayer_val
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (atom : RetainedDisjointDeletionAtom first.site second.site) :
  (steps.leftTarget.layers.atomLayer
      (steps.leftCompositeAtomEquiv first second disjoint atom)).1 =
      (source.layers.atomLayer atom.1).1 := by
  change (steps.leftTarget.layers.atomLayer
    (steps.deleteSecond.atomEquiv
      (retainedAtomForDisjointSecondStep first second.site disjoint
        steps.deleteSecond steps.deleteSecond_site atom))).1 = _
  calc
    _ = (firstTarget.layers.atomLayer
        (retainedAtomForDisjointSecondStep first second.site disjoint
          steps.deleteSecond steps.deleteSecond_site atom).1).1 := by
      have h := congrArg Subtype.val
        (steps.deleteSecond.atomLayer_map
          (retainedAtomForDisjointSecondStep first second.site disjoint
            steps.deleteSecond steps.deleteSecond_site atom))
      simpa only [AtomLayer.val_cast] using h
    _ = (firstTarget.layers.atomLayer
        (first.atomEquiv ⟨atom.1, atom.2.1⟩)).1 := by
      rw [retainedAtomForDisjointSecondStep_val]
    _ = (source.layers.atomLayer atom.1).1 := by
      have h := congrArg Subtype.val
        (first.atomLayer_map ⟨atom.1, atom.2.1⟩)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeAtomLayer_val
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (atom : RetainedDisjointDeletionAtom first.site second.site) :
  (steps.rightTarget.layers.atomLayer
      (steps.rightCompositeAtomEquiv first second disjoint atom)).1 =
      (source.layers.atomLayer atom.1).1 := by
  change (steps.rightTarget.layers.atomLayer
    (steps.deleteFirst.atomEquiv
      (retainedAtomForDisjointSecondStep second first.site disjoint.symm
        steps.deleteFirst steps.deleteFirst_site
        (retainedDisjointDeletionAtomSwap first.site second.site atom)))).1 = _
  calc
    _ = (secondTarget.layers.atomLayer
        (retainedAtomForDisjointSecondStep second first.site disjoint.symm
          steps.deleteFirst steps.deleteFirst_site
          (retainedDisjointDeletionAtomSwap first.site second.site atom)).1).1 := by
      have h := congrArg Subtype.val
        (steps.deleteFirst.atomLayer_map
          (retainedAtomForDisjointSecondStep second first.site disjoint.symm
            steps.deleteFirst steps.deleteFirst_site
            (retainedDisjointDeletionAtomSwap first.site second.site atom)))
      simpa only [AtomLayer.val_cast] using h
    _ = (secondTarget.layers.atomLayer
        (second.atomEquiv ⟨atom.1, atom.2.2⟩)).1 := by
      rw [retainedAtomForDisjointSecondStep_val]
      apply congrArg (fun targetAtom ↦
        (secondTarget.layers.atomLayer targetAtom).1)
      apply congrArg second.atomEquiv
      apply Subtype.ext
      rfl
    _ = (source.layers.atomLayer atom.1).1 := by
      have h := congrArg Subtype.val
        (second.atomLayer_map ⟨atom.1, atom.2.2⟩)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeStartLayer_val
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (line : source.incidence.Line) :
    (steps.leftTarget.layers.startLayer
      (steps.deleteSecond.lineEquiv (first.lineEquiv line))).1 =
      (source.layers.startLayer line).1 := by
  calc
    _ = (firstTarget.layers.startLayer (first.lineEquiv line)).1 := by
      have h := congrArg Subtype.val
        (steps.deleteSecond.startLayer_map (first.lineEquiv line))
      simpa only [AtomLayer.val_cast] using h
    _ = (source.layers.startLayer line).1 := by
      have h := congrArg Subtype.val (first.startLayer_map line)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeStartLayer_val
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (line : source.incidence.Line) :
    (steps.rightTarget.layers.startLayer
      (steps.deleteFirst.lineEquiv (second.lineEquiv line))).1 =
      (source.layers.startLayer line).1 := by
  calc
    _ = (secondTarget.layers.startLayer (second.lineEquiv line)).1 := by
      have h := congrArg Subtype.val
        (steps.deleteFirst.startLayer_map (second.lineEquiv line))
      simpa only [AtomLayer.val_cast] using h
    _ = (source.layers.startLayer line).1 := by
      have h := congrArg Subtype.val (second.startLayer_map line)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionEdgeDisjointSecondSteps.leftCompositeFinishLayer_code
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (line : source.incidence.Line) :
    FinishLayer.exactCode
      (steps.leftTarget.layers.finishLayer
        (steps.deleteSecond.lineEquiv (first.lineEquiv line))) =
      FinishLayer.exactCode (source.layers.finishLayer line) := by
  calc
    _ = FinishLayer.exactCode
        (firstTarget.layers.finishLayer (first.lineEquiv line)) := by
      have h := congrArg FinishLayer.exactCode
        (steps.deleteSecond.finishLayer_map (first.lineEquiv line))
      simpa only [FinishLayer.exactCode_cast] using h
    _ = FinishLayer.exactCode (source.layers.finishLayer line) := by
      have h := congrArg FinishLayer.exactCode (first.finishLayer_map line)
      simpa only [FinishLayer.exactCode_cast] using h

private theorem ODeletionEdgeDisjointSecondSteps.rightCompositeFinishLayer_code
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (line : source.incidence.Line) :
    FinishLayer.exactCode
      (steps.rightTarget.layers.finishLayer
        (steps.deleteFirst.lineEquiv (second.lineEquiv line))) =
      FinishLayer.exactCode (source.layers.finishLayer line) := by
  calc
    _ = FinishLayer.exactCode
        (secondTarget.layers.finishLayer (second.lineEquiv line)) := by
      have h := congrArg FinishLayer.exactCode
        (steps.deleteFirst.finishLayer_map (second.lineEquiv line))
      simpa only [FinishLayer.exactCode_cast] using h
    _ = FinishLayer.exactCode (source.layers.finishLayer line) := by
      have h := congrArg FinishLayer.exactCode (second.finishLayer_map line)
      simpa only [FinishLayer.exactCode_cast] using h

/-! ## Exact comparison of the final incidence data -/

private noncomputable def
    ODeletionEdgeDisjointSecondSteps.finalIncidenceIso
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    RawIncidenceIso steps.leftTarget.incidence steps.rightTarget.incidence where
  atomEquiv := steps.finalAtomEquiv first second disjoint
  edgeEquiv := steps.finalEdgeEquiv first second disjoint
  portEquiv := steps.finalPortEquiv first second disjoint
  lineEquiv := steps.finalLineEquiv first second disjoint
  linkEquiv := steps.finalLinkEquiv first second disjoint
  atomKind_map atom := by
    rcases (steps.leftCompositeAtomEquiv first second disjoint).surjective atom
      with ⟨sourceAtom, rfl⟩
    rw [steps.finalAtomEquiv_composite_map first second disjoint]
    exact (steps.rightCompositeAtomKind_map first second disjoint sourceAtom).trans
      (steps.leftCompositeAtomKind_map first second disjoint sourceAtom).symm
  edgeForm_map edge := by
    rcases (steps.leftCompositeEdgeMap_surjective first second disjoint) edge
      with ⟨sourceEdge, rfl⟩
    change steps.rightTarget.incidence.edgeForm
        (steps.finalEdgeEquiv first second disjoint
          (steps.deleteSecond.edgeMap (first.edgeMap sourceEdge))) =
      steps.leftTarget.incidence.edgeForm
        (steps.deleteSecond.edgeMap (first.edgeMap sourceEdge))
    rw [steps.finalEdgeEquiv_composite_map first second disjoint]
    exact (steps.compositeEdgeForm_eq first second disjoint sourceEdge).symm
  portEdge_map port := by
    rcases (steps.leftCompositePortEquiv first second disjoint).surjective port
      with ⟨sourcePort, rfl⟩
    rw [steps.finalPortEquiv_composite_map first second disjoint,
      steps.rightCompositePortEdge_map first second disjoint,
      steps.leftCompositePortEdge_map first second disjoint,
      steps.finalEdgeEquiv_composite_map first second disjoint]
  portAtom_map port := by
    rcases (steps.leftCompositePortEquiv first second disjoint).surjective port
      with ⟨sourcePort, rfl⟩
    rw [steps.finalPortEquiv_composite_map first second disjoint,
      steps.rightCompositePortAtom_map first second disjoint,
      steps.leftCompositePortAtom_map first second disjoint,
      steps.finalAtomEquiv_composite_map first second disjoint]
  portSide_map port := by
    rcases (steps.leftCompositePortEquiv first second disjoint).surjective port
      with ⟨sourcePort, rfl⟩
    rw [steps.finalPortEquiv_composite_map first second disjoint,
      steps.rightCompositePortSide_map first second disjoint,
      steps.leftCompositePortSide_map first second disjoint]
  lineOfEdge_map edge := by
    rcases (steps.leftCompositeEdgeMap_surjective first second disjoint) edge
      with ⟨sourceEdge, rfl⟩
    change steps.rightTarget.incidence.lineOfEdge
        (steps.finalEdgeEquiv first second disjoint
          (steps.deleteSecond.edgeMap (first.edgeMap sourceEdge))) =
      steps.finalLineEquiv first second disjoint
        (steps.leftTarget.incidence.lineOfEdge
          (steps.deleteSecond.edgeMap (first.edgeMap sourceEdge)))
    rw [steps.finalEdgeEquiv_composite_map first second disjoint,
      steps.rightCompositeLineOfEdge_map first second disjoint,
      steps.leftCompositeLineOfEdge_map first second disjoint,
      steps.finalLineEquiv_composite_map first second disjoint]

@[simp]
private theorem
    ODeletionEdgeDisjointSecondSteps.finalIncidenceIso_bottomEnd_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (endEdge : source.incidence.BottomEnd) :
    (steps.finalIncidenceIso first second disjoint).bottomEndEquiv
        (steps.deleteSecond.bottomEndEquiv
          (first.bottomEndEquiv endEdge)) =
      steps.deleteFirst.bottomEndEquiv
        (second.bottomEndEquiv endEdge) := by
  apply Subtype.ext
  change steps.finalEdgeEquiv first second disjoint
      (steps.deleteSecond.bottomEndEquiv
        (first.bottomEndEquiv endEdge)).1 =
    (steps.deleteFirst.bottomEndEquiv
      (second.bottomEndEquiv endEdge)).1
  rw [steps.deleteSecond.bottomEndEquiv_edge,
    first.bottomEndEquiv_edge,
    steps.deleteFirst.bottomEndEquiv_edge,
    second.bottomEndEquiv_edge,
    steps.finalEdgeEquiv_composite_map first second disjoint]

@[simp]
private theorem
    ODeletionEdgeDisjointSecondSteps.finalIncidenceIso_topEnd_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (endEdge : source.incidence.TopEnd) :
    (steps.finalIncidenceIso first second disjoint).topEndEquiv
        (steps.deleteSecond.topEndEquiv
          (first.topEndEquiv endEdge)) =
      steps.deleteFirst.topEndEquiv
        (second.topEndEquiv endEdge) := by
  apply Subtype.ext
  change steps.finalEdgeEquiv first second disjoint
      (steps.deleteSecond.topEndEquiv
        (first.topEndEquiv endEdge)).1 =
    (steps.deleteFirst.topEndEquiv
      (second.topEndEquiv endEdge)).1
  rw [steps.deleteSecond.topEndEquiv_edge,
    first.topEndEquiv_edge,
    steps.deleteFirst.topEndEquiv_edge,
    second.topEndEquiv_edge,
    steps.finalEdgeEquiv_composite_map first second disjoint]

/-- The two certified orders of an edge-disjoint double O-deletion have
exactly isomorphic final molecule data. -/
noncomputable def ODeletionEdgeDisjointSecondSteps.finalTargetIso
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint) :
    MoleculeDataIso steps.leftTarget steps.rightTarget where
  incidenceIso := steps.finalIncidenceIso first second disjoint
  bounds_eq :=
    (first.bounds_eq.trans steps.deleteSecond.bounds_eq).symm.trans
      (second.bounds_eq.trans steps.deleteFirst.bounds_eq)
  atomLayer_map atom := by
    rcases (steps.leftCompositeAtomEquiv first second disjoint).surjective atom
      with ⟨sourceAtom, rfl⟩
    change (steps.rightTarget.layers.atomLayer
        (steps.finalAtomEquiv first second disjoint
          (steps.leftCompositeAtomEquiv first second disjoint sourceAtom))).1 =
      (steps.leftTarget.layers.atomLayer
        (steps.leftCompositeAtomEquiv first second disjoint sourceAtom)).1
    rw [steps.finalAtomEquiv_composite_map first second disjoint]
    exact (steps.rightCompositeAtomLayer_val
      first second disjoint sourceAtom).trans
        (steps.leftCompositeAtomLayer_val
          first second disjoint sourceAtom).symm
  startLayer_map line := by
    rcases (first.lineEquiv.trans steps.deleteSecond.lineEquiv).surjective line
      with ⟨sourceLine, rfl⟩
    change (steps.rightTarget.layers.startLayer
        (steps.finalLineEquiv first second disjoint
          (steps.deleteSecond.lineEquiv (first.lineEquiv sourceLine)))).1 =
      (steps.leftTarget.layers.startLayer
        (steps.deleteSecond.lineEquiv (first.lineEquiv sourceLine))).1
    rw [steps.finalLineEquiv_composite_map first second disjoint]
    exact (steps.rightCompositeStartLayer_val
      first second disjoint sourceLine).trans
        (steps.leftCompositeStartLayer_val
          first second disjoint sourceLine).symm
  finishLayer_map line := by
    rcases (first.lineEquiv.trans steps.deleteSecond.lineEquiv).surjective line
      with ⟨sourceLine, rfl⟩
    change FinishLayer.exactCode
        (steps.rightTarget.layers.finishLayer
          (steps.finalLineEquiv first second disjoint
            (steps.deleteSecond.lineEquiv (first.lineEquiv sourceLine)))) =
      FinishLayer.exactCode
        (steps.leftTarget.layers.finishLayer
          (steps.deleteSecond.lineEquiv (first.lineEquiv sourceLine)))
    rw [steps.finalLineEquiv_composite_map first second disjoint]
    exact (steps.rightCompositeFinishLayer_code
      first second disjoint sourceLine).trans
        (steps.leftCompositeFinishLayer_code
          first second disjoint sourceLine).symm
  linkEnds_map link := by
    rcases (first.linkEquiv.trans steps.deleteSecond.linkEquiv).surjective link
      with ⟨sourceLink, rfl⟩
    change steps.rightTarget.links.linkEnds
        (steps.finalLinkEquiv first second disjoint
          (steps.deleteSecond.linkEquiv (first.linkEquiv sourceLink))) =
      Sym2.map
        (steps.finalIncidenceIso first second disjoint).bottomEndEquiv
        (steps.leftTarget.links.linkEnds
          (steps.deleteSecond.linkEquiv (first.linkEquiv sourceLink)))
    rw [steps.finalLinkEquiv_composite_map first second disjoint,
      steps.deleteFirst.linkEnds_map, second.linkEnds_map,
      steps.deleteSecond.linkEnds_map, first.linkEnds_map]
    induction source.links.linkEnds sourceLink using Sym2.inductionOn with
    | _ firstEnd secondEnd => simp

/-- The final-target isomorphism commutes with both composite edge maps. -/
@[simp]
theorem ODeletionEdgeDisjointSecondSteps.finalTargetIso_edgeEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (edge : source.incidence.Edge) :
    (steps.finalTargetIso first second disjoint).incidenceIso.edgeEquiv
        (steps.deleteSecond.edgeMap (first.edgeMap edge)) =
      steps.deleteFirst.edgeMap (second.edgeMap edge) :=
  steps.finalEdgeEquiv_composite_map first second disjoint edge

/-- The final-target isomorphism commutes with both composite line maps. -/
@[simp]
theorem ODeletionEdgeDisjointSecondSteps.finalTargetIso_lineEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (line : source.incidence.Line) :
    (steps.finalTargetIso first second disjoint).incidenceIso.lineEquiv
        (steps.deleteSecond.lineEquiv (first.lineEquiv line)) =
      steps.deleteFirst.lineEquiv (second.lineEquiv line) :=
  steps.finalLineEquiv_composite_map first second disjoint line

/-- The final-target isomorphism commutes with both composite link maps. -/
@[simp]
theorem ODeletionEdgeDisjointSecondSteps.finalTargetIso_linkEquiv_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (link : source.incidence.Link) :
    (steps.finalTargetIso first second disjoint).incidenceIso.linkEquiv
        (steps.deleteSecond.linkEquiv (first.linkEquiv link)) =
      steps.deleteFirst.linkEquiv (second.linkEquiv link) :=
  steps.finalLinkEquiv_composite_map first second disjoint link

/-- The final-target isomorphism commutes with both composite bottom-end
maps. -/
@[simp]
theorem
    ODeletionEdgeDisjointSecondSteps.finalTargetIso_bottomEnd_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (endEdge : source.incidence.BottomEnd) :
    (steps.finalTargetIso first second disjoint).incidenceIso.bottomEndEquiv
        (steps.deleteSecond.bottomEndEquiv (first.bottomEndEquiv endEdge)) =
      steps.deleteFirst.bottomEndEquiv (second.bottomEndEquiv endEdge) :=
  steps.finalIncidenceIso_bottomEnd_composite_map
    first second disjoint endEdge

/-- The final-target isomorphism commutes with both composite top-end maps. -/
@[simp]
theorem ODeletionEdgeDisjointSecondSteps.finalTargetIso_topEnd_composite_map
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (endEdge : source.incidence.TopEnd) :
    (steps.finalTargetIso first second disjoint).incidenceIso.topEndEquiv
        (steps.deleteSecond.topEndEquiv (first.topEndEquiv endEdge)) =
      steps.deleteFirst.topEndEquiv (second.topEndEquiv endEdge) :=
  steps.finalIncidenceIso_topEnd_composite_map
    first second disjoint endEdge

/-! ## Line-coherent completion of the disjoint local peak -/

/-- An edge-disjoint local peak with certified second steps forms a
line-coherent terminal diamond as soon as the left double-deletion target is
supplied with one terminal completion. -/
noncomputable def
    ODeletionLineCoherentTerminalDiamondWitness.of_edge_disjoint_second_steps
    {source firstTarget secondTarget normal : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (completion : AllODeletion steps.leftTarget normal) :
    ODeletionLineCoherentTerminalDiamondWitness first second := by
  cases completion with
  | done data wellFormed isCMolecule =>
      let finalIso := steps.finalTargetIso first second disjoint
      exact {
        leftNormal := steps.leftTarget
        rightNormal := steps.rightTarget
        leftCompletion := AllODeletion.step steps.deleteSecond
          (AllODeletion.done steps.leftTarget wellFormed isCMolecule)
        rightCompletion := AllODeletion.step steps.deleteFirst
          (AllODeletion.done steps.rightTarget
            (finalIso.wellFormed wellFormed)
            (finalIso.incidenceIso.isCMolecule isCMolecule))
        targetIso := finalIso
        lineEquiv_map := by
          intro line
          exact steps.finalTargetIso_lineEquiv_composite_map
            first second disjoint line
      }

  | @step _ middle _ next rest =>
      let finalIso := steps.finalTargetIso first second disjoint
      let transportedNext := next.precomposeSourceIso finalIso
      exact {
        leftNormal := normal
        rightNormal := normal
        leftCompletion := AllODeletion.step steps.deleteSecond
          (AllODeletion.step next rest)
        rightCompletion := AllODeletion.step steps.deleteFirst
          (AllODeletion.step transportedNext rest)
        targetIso := MoleculeDataIso.refl normal
        lineEquiv_map := by
          intro line
          change rest.lineEquiv
              (next.lineEquiv
                (steps.deleteSecond.lineEquiv (first.lineEquiv line))) =
            rest.lineEquiv
              (transportedNext.lineEquiv
                (steps.deleteFirst.lineEquiv (second.lineEquiv line)))
          apply congrArg rest.lineEquiv
          rw [ODeletion.precomposeSourceIso_lineEquiv_apply]
          apply congrArg next.lineEquiv
          apply finalIso.incidenceIso.lineEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact steps.finalTargetIso_lineEquiv_composite_map
            first second disjoint line
      }

/-- A normalized left double-deletion target supplies the one completion
needed by the edge-disjoint terminal-diamond construction. -/
theorem oDeletionLineCoherentTerminalDiamond_of_edge_disjoint_second_steps
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges)
    (steps : ODeletionEdgeDisjointSecondSteps first second disjoint)
    (completion : Nonempty (AllODeletedCMolecule steps.leftTarget)) :
    Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second) := by
  rcases completion with ⟨result⟩
  exact ⟨.of_edge_disjoint_second_steps
    first second disjoint steps result.deletion⟩

/-- With normalization and certified disjoint second steps, the full local
criterion reduces exactly to distinct-atom peaks whose removed-edge sets
overlap. -/
theorem
    oDeletionLineCoherentTerminalDiamondCriterion_of_edge_disjoint_second_steps
    (normalization : ∀ data : MoleculeData,
      data.WellFormed → Nonempty (AllODeletedCMolecule data))
    (second_steps : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget)
      (disjoint : Disjoint
        first.site.removedEdges second.site.removedEdges),
      Nonempty (ODeletionEdgeDisjointSecondSteps first second disjoint))
    (overlapping_distinct_atoms : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget),
      first.site.atom ≠ second.site.atom →
      ¬ Disjoint first.site.removedEdges second.site.removedEdges →
      Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)) :
    ODeletionLineCoherentTerminalDiamondCriterion := by
  apply oDeletionLineCoherentTerminalDiamondCriterion_of_distinct_atoms
    normalization
  intro source firstTarget secondTarget first second atom_ne
  by_cases disjoint :
      Disjoint first.site.removedEdges second.site.removedEdges
  · rcases second_steps first second disjoint with ⟨steps⟩
    exact oDeletionLineCoherentTerminalDiamond_of_edge_disjoint_second_steps
      first second disjoint steps
        (normalization steps.leftTarget steps.deleteSecond.targetWellFormed)
  · exact overlapping_distinct_atoms first second atom_ne disjoint

end

end Boltzmann.Molecule
