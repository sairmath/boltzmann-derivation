module

public import Boltzmann.Molecule.ODeletionDistinctAtomSecondSteps

/-!
# Final-target comparison for distinct-atom O-deletions

This module starts from the canonical second-step construction and proves the
remaining quotient and carrier coherence under the exact composite edge-form
boundary.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private theorem
    ODeletionDistinctAtomSecondSteps.rightComposite_eq_of_firstMap_eq
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    {left right : source.incidence.Edge}
    (mapsEq : steps.firstStep.deletion.edgeMap left =
      steps.firstStep.deletion.edgeMap right) :
    steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap left) =
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap right) := by
  rcases (steps.firstStep.deletion.edgeMap_eq_iff left right).mp mapsEq with
    edgesEq | firstFiber | secondFiber
  · subst right
    rfl
  · rw [steps.firstStep.deletion_site] at firstFiber
    simp only [OStrandAt.edges, Finset.mem_insert,
      Finset.mem_singleton] at firstFiber
    apply (steps.deleteFirst.deletion.edgeMap_eq_iff _ _).mpr
    apply Or.inr
    apply Or.inl
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq]
    simp only [ODeletionSite.mapOfDistinctAtomDeletion_first_lower,
      ODeletionSite.mapOfDistinctAtomDeletion_first_upper,
      OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rcases firstFiber.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases firstFiber.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rw [steps.firstStep.deletion_site] at secondFiber
    simp only [OStrandAt.edges, Finset.mem_insert,
      Finset.mem_singleton] at secondFiber
    apply (steps.deleteFirst.deletion.edgeMap_eq_iff _ _).mpr
    apply Or.inr
    apply Or.inr
    rw [steps.deleteFirst.deletion_site,
      steps.firstSiteAfterSecond_eq]
    simp only [ODeletionSite.mapOfDistinctAtomDeletion_second_lower,
      ODeletionSite.mapOfDistinctAtomDeletion_second_upper,
      OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rcases secondFiber.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases secondFiber.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem
    ODeletionDistinctAtomSecondSteps.leftComposite_eq_of_secondMap_eq
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    {left right : source.incidence.Edge}
    (mapsEq : steps.secondStep.deletion.edgeMap left =
      steps.secondStep.deletion.edgeMap right) :
    steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap left) =
      steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap right) := by
  rcases (steps.secondStep.deletion.edgeMap_eq_iff left right).mp mapsEq with
    edgesEq | firstFiber | secondFiber
  · subst right
    rfl
  · rw [steps.secondStep.deletion_site] at firstFiber
    simp only [OStrandAt.edges, Finset.mem_insert,
      Finset.mem_singleton] at firstFiber
    apply (steps.deleteSecond.deletion.edgeMap_eq_iff _ _).mpr
    apply Or.inr
    apply Or.inl
    rw [steps.deleteSecond.deletion_site,
      steps.secondSiteAfterFirst_eq]
    simp only [ODeletionSite.mapOfDistinctAtomDeletion_first_lower,
      ODeletionSite.mapOfDistinctAtomDeletion_first_upper,
      OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rcases firstFiber.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases firstFiber.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rw [steps.secondStep.deletion_site] at secondFiber
    simp only [OStrandAt.edges, Finset.mem_insert,
      Finset.mem_singleton] at secondFiber
    apply (steps.deleteSecond.deletion.edgeMap_eq_iff _ _).mpr
    apply Or.inr
    apply Or.inr
    rw [steps.deleteSecond.deletion_site,
      steps.secondSiteAfterFirst_eq]
    simp only [ODeletionSite.mapOfDistinctAtomDeletion_second_lower,
      ODeletionSite.mapOfDistinctAtomDeletion_second_upper,
      OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rcases secondFiber.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases secondFiber.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The two composite edge quotients have the same kernel.  This proof is
shape-independent: it uses only that each second deletion is taken at the
exact transported site. -/
theorem ODeletionDistinctAtomSecondSteps.compositeEdgeMap_sameKernel
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (left right : source.incidence.Edge) :
    steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap left) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap right) ↔
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap left) =
        steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap right) := by
  constructor
  · intro leftEq
    rcases (steps.deleteSecond.deletion.edgeMap_eq_iff _ _).mp leftEq with
      firstMapsEq | firstFiber | secondFiber
    · exact steps.rightComposite_eq_of_firstMap_eq firstMapsEq
    · rw [steps.deleteSecond.deletion_site,
        steps.secondSiteAfterFirst_eq] at firstFiber
      simp only [ODeletionSite.mapOfDistinctAtomDeletion_first_lower,
        ODeletionSite.mapOfDistinctAtomDeletion_first_upper,
        OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at firstFiber
      have center :
          steps.deleteFirst.deletion.edgeMap
                (steps.secondStep.deletion.edgeMap secondSite.first.lower) =
            steps.deleteFirst.deletion.edgeMap
                (steps.secondStep.deletion.edgeMap secondSite.first.upper) := by
        apply congrArg steps.deleteFirst.deletion.edgeMap
        have h := steps.secondStep.deletion.first_edges_identified
        rw [steps.secondStep.deletion_site] at h
        exact h
      rcases firstFiber.1 with leftLowerEq | leftUpperEq <;>
        rcases firstFiber.2 with rightLowerEq | rightUpperEq
      · exact (steps.rightComposite_eq_of_firstMap_eq leftLowerEq).trans
          (steps.rightComposite_eq_of_firstMap_eq rightLowerEq).symm
      · exact (steps.rightComposite_eq_of_firstMap_eq leftLowerEq).trans
          (center.trans
            (steps.rightComposite_eq_of_firstMap_eq rightUpperEq).symm)
      · exact (steps.rightComposite_eq_of_firstMap_eq leftUpperEq).trans
          (center.symm.trans
            (steps.rightComposite_eq_of_firstMap_eq rightLowerEq).symm)
      · exact (steps.rightComposite_eq_of_firstMap_eq leftUpperEq).trans
          (steps.rightComposite_eq_of_firstMap_eq rightUpperEq).symm
    · rw [steps.deleteSecond.deletion_site,
        steps.secondSiteAfterFirst_eq] at secondFiber
      simp only [ODeletionSite.mapOfDistinctAtomDeletion_second_lower,
        ODeletionSite.mapOfDistinctAtomDeletion_second_upper,
        OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at secondFiber
      have center :
          steps.deleteFirst.deletion.edgeMap
                (steps.secondStep.deletion.edgeMap secondSite.second.lower) =
            steps.deleteFirst.deletion.edgeMap
                (steps.secondStep.deletion.edgeMap secondSite.second.upper) := by
        apply congrArg steps.deleteFirst.deletion.edgeMap
        have h := steps.secondStep.deletion.second_edges_identified
        rw [steps.secondStep.deletion_site] at h
        exact h
      rcases secondFiber.1 with leftLowerEq | leftUpperEq <;>
        rcases secondFiber.2 with rightLowerEq | rightUpperEq
      · exact (steps.rightComposite_eq_of_firstMap_eq leftLowerEq).trans
          (steps.rightComposite_eq_of_firstMap_eq rightLowerEq).symm
      · exact (steps.rightComposite_eq_of_firstMap_eq leftLowerEq).trans
          (center.trans
            (steps.rightComposite_eq_of_firstMap_eq rightUpperEq).symm)
      · exact (steps.rightComposite_eq_of_firstMap_eq leftUpperEq).trans
          (center.symm.trans
            (steps.rightComposite_eq_of_firstMap_eq rightLowerEq).symm)
      · exact (steps.rightComposite_eq_of_firstMap_eq leftUpperEq).trans
          (steps.rightComposite_eq_of_firstMap_eq rightUpperEq).symm
  · intro rightEq
    rcases (steps.deleteFirst.deletion.edgeMap_eq_iff _ _).mp rightEq with
      secondMapsEq | firstFiber | secondFiber
    · exact steps.leftComposite_eq_of_secondMap_eq secondMapsEq
    · rw [steps.deleteFirst.deletion_site,
        steps.firstSiteAfterSecond_eq] at firstFiber
      simp only [ODeletionSite.mapOfDistinctAtomDeletion_first_lower,
        ODeletionSite.mapOfDistinctAtomDeletion_first_upper,
        OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at firstFiber
      have center :
          steps.deleteSecond.deletion.edgeMap
                (steps.firstStep.deletion.edgeMap firstSite.first.lower) =
            steps.deleteSecond.deletion.edgeMap
                (steps.firstStep.deletion.edgeMap firstSite.first.upper) := by
        apply congrArg steps.deleteSecond.deletion.edgeMap
        have h := steps.firstStep.deletion.first_edges_identified
        rw [steps.firstStep.deletion_site] at h
        exact h
      rcases firstFiber.1 with leftLowerEq | leftUpperEq <;>
        rcases firstFiber.2 with rightLowerEq | rightUpperEq
      · exact (steps.leftComposite_eq_of_secondMap_eq leftLowerEq).trans
          (steps.leftComposite_eq_of_secondMap_eq rightLowerEq).symm
      · exact (steps.leftComposite_eq_of_secondMap_eq leftLowerEq).trans
          (center.trans
            (steps.leftComposite_eq_of_secondMap_eq rightUpperEq).symm)
      · exact (steps.leftComposite_eq_of_secondMap_eq leftUpperEq).trans
          (center.symm.trans
            (steps.leftComposite_eq_of_secondMap_eq rightLowerEq).symm)
      · exact (steps.leftComposite_eq_of_secondMap_eq leftUpperEq).trans
          (steps.leftComposite_eq_of_secondMap_eq rightUpperEq).symm
    · rw [steps.deleteFirst.deletion_site,
        steps.firstSiteAfterSecond_eq] at secondFiber
      simp only [ODeletionSite.mapOfDistinctAtomDeletion_second_lower,
        ODeletionSite.mapOfDistinctAtomDeletion_second_upper,
        OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at secondFiber
      have center :
          steps.deleteSecond.deletion.edgeMap
                (steps.firstStep.deletion.edgeMap firstSite.second.lower) =
            steps.deleteSecond.deletion.edgeMap
                (steps.firstStep.deletion.edgeMap firstSite.second.upper) := by
        apply congrArg steps.deleteSecond.deletion.edgeMap
        have h := steps.firstStep.deletion.second_edges_identified
        rw [steps.firstStep.deletion_site] at h
        exact h
      rcases secondFiber.1 with leftLowerEq | leftUpperEq <;>
        rcases secondFiber.2 with rightLowerEq | rightUpperEq
      · exact (steps.leftComposite_eq_of_secondMap_eq leftLowerEq).trans
          (steps.leftComposite_eq_of_secondMap_eq rightLowerEq).symm
      · exact (steps.leftComposite_eq_of_secondMap_eq leftLowerEq).trans
          (center.trans
            (steps.leftComposite_eq_of_secondMap_eq rightUpperEq).symm)
      · exact (steps.leftComposite_eq_of_secondMap_eq leftUpperEq).trans
          (center.symm.trans
            (steps.leftComposite_eq_of_secondMap_eq rightLowerEq).symm)
      · exact (steps.leftComposite_eq_of_secondMap_eq leftUpperEq).trans
          (steps.leftComposite_eq_of_secondMap_eq rightUpperEq).symm

private abbrev RetainedDistinctDeletionAtom
    {M : RawIncidence} (first second : ODeletionSite M) :=
  {atom : M.Atom // atom ≠ first.atom ∧ atom ≠ second.atom}

private def retainedDistinctDeletionAtomSwap
    {M : RawIncidence} (first second : ODeletionSite M) :
    RetainedDistinctDeletionAtom first second ≃
      RetainedDistinctDeletionAtom second first where
  toFun atom := ⟨atom.1, atom.2.2, atom.2.1⟩
  invFun atom := ⟨atom.1, atom.2.2, atom.2.1⟩
  left_inv atom := by apply Subtype.ext; rfl
  right_inv atom := by apply Subtype.ext; rfl

private theorem distinctSecondStep_site_atom
    {source middle target : MoleculeData}
    (deletedSite other : ODeletionSite source.incidence)
    (deletion : ODeletion source middle)
    (deletionSiteEq : deletion.site = deletedSite)
    (hatoms : deletedSite.atom ≠ other.atom)
    (next : ODeletion middle target)
    (siteEq : next.site =
      other.mapOfDistinctAtomDeletion deletion (by
        simpa only [deletionSiteEq] using hatoms)) :
    next.site.atom = deletion.atomEquiv
      ⟨other.atom, by
        simpa only [deletionSiteEq] using hatoms.symm⟩ := by
  rw [siteEq, ODeletionSite.mapOfDistinctAtomDeletion_atom]

private def retainedAtomForDistinctSecondStep
    {source middle target : MoleculeData}
    (deletedSite other : ODeletionSite source.incidence)
    (deletion : ODeletion source middle)
    (deletionSiteEq : deletion.site = deletedSite)
    (hatoms : deletedSite.atom ≠ other.atom)
    (next : ODeletion middle target)
    (siteEq : next.site =
      other.mapOfDistinctAtomDeletion deletion (by
        simpa only [deletionSiteEq] using hatoms))
    (atom : RetainedDistinctDeletionAtom deletedSite other) :
    RetainedODeletionAtom next.site := ⟨
  deletion.atomEquiv ⟨atom.1, by
    simpa only [deletionSiteEq] using atom.2.1⟩, by
  intro mappedEq
  apply atom.2.2
  have imageEq :
      deletion.atomEquiv ⟨atom.1, by
          simpa only [deletionSiteEq] using atom.2.1⟩ =
        deletion.atomEquiv ⟨other.atom, by
          simpa only [deletionSiteEq] using hatoms.symm⟩ :=
    mappedEq.trans
      (distinctSecondStep_site_atom deletedSite other deletion
        deletionSiteEq hatoms next siteEq)
  exact congrArg Subtype.val (deletion.atomEquiv.injective imageEq)⟩

@[simp] private theorem retainedAtomForDistinctSecondStep_val
    {source middle target : MoleculeData}
    (deletedSite other : ODeletionSite source.incidence)
    (deletion : ODeletion source middle)
    (deletionSiteEq : deletion.site = deletedSite)
    (hatoms : deletedSite.atom ≠ other.atom)
    (next : ODeletion middle target)
    (siteEq : next.site =
      other.mapOfDistinctAtomDeletion deletion (by
        simpa only [deletionSiteEq] using hatoms))
    (atom : RetainedDistinctDeletionAtom deletedSite other) :
    (retainedAtomForDistinctSecondStep deletedSite other deletion
      deletionSiteEq hatoms next siteEq atom).1 =
      deletion.atomEquiv ⟨atom.1, by
        simpa only [deletionSiteEq] using atom.2.1⟩ :=
  rfl

private def compositeAtomEquivOfDistinctSecondStep
    {source middle target : MoleculeData}
    (deletedSite other : ODeletionSite source.incidence)
    (deletion : ODeletion source middle)
    (deletionSiteEq : deletion.site = deletedSite)
    (hatoms : deletedSite.atom ≠ other.atom)
    (next : ODeletion middle target)
    (siteEq : next.site =
      other.mapOfDistinctAtomDeletion deletion (by
        simpa only [deletionSiteEq] using hatoms)) :
    RetainedDistinctDeletionAtom deletedSite other ≃
      target.incidence.Atom where
  toFun atom := next.atomEquiv
    (retainedAtomForDistinctSecondStep deletedSite other deletion
      deletionSiteEq hatoms next siteEq atom)
  invFun targetAtom := by
    let middleAtom : RetainedODeletionAtom next.site :=
      next.atomEquiv.symm targetAtom
    let sourceAtom : RetainedODeletionAtom deletion.site :=
      deletion.atomEquiv.symm middleAtom.1
    refine ⟨sourceAtom.1, ?_, ?_⟩
    · simpa only [deletionSiteEq] using sourceAtom.2
    · intro sourceEq
      apply middleAtom.2
      calc
        middleAtom.1 = deletion.atomEquiv sourceAtom := by
          exact (deletion.atomEquiv.apply_symm_apply middleAtom.1).symm
        _ = deletion.atomEquiv ⟨other.atom, by
              simpa only [deletionSiteEq] using hatoms.symm⟩ := by
          apply congrArg deletion.atomEquiv
          exact Subtype.ext sourceEq
        _ = next.site.atom :=
          (distinctSecondStep_site_atom deletedSite other deletion
            deletionSiteEq hatoms next siteEq).symm
  left_inv atom := by
    apply Subtype.ext
    simp [retainedAtomForDistinctSecondStep]
  right_inv targetAtom := by
    apply next.atomEquiv.symm.injective
    simp [retainedAtomForDistinctSecondStep]

private def ODeletionDistinctAtomSecondSteps.leftCompositeAtomEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    RetainedDistinctDeletionAtom firstSite secondSite ≃
      steps.deleteSecond.target.incidence.Atom :=
  compositeAtomEquivOfDistinctSecondStep firstSite secondSite
    steps.firstStep.deletion steps.firstStep.deletion_site hatoms
    steps.deleteSecond.deletion
    (steps.deleteSecond.deletion_site.trans
      steps.secondSiteAfterFirst_eq)

private def ODeletionDistinctAtomSecondSteps.rightCompositeAtomEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    RetainedDistinctDeletionAtom firstSite secondSite ≃
      steps.deleteFirst.target.incidence.Atom :=
  (retainedDistinctDeletionAtomSwap firstSite secondSite).trans
    (compositeAtomEquivOfDistinctSecondStep secondSite firstSite
      steps.secondStep.deletion steps.secondStep.deletion_site hatoms.symm
      steps.deleteFirst.deletion
      (steps.deleteFirst.deletion_site.trans
        steps.firstSiteAfterSecond_eq))

private abbrev RetainedDistinctDeletionPort
    {M : RawIncidence} (first second : ODeletionSite M) :=
  {port : M.Port //
    M.portAtom port ≠ first.atom ∧ M.portAtom port ≠ second.atom}

private def retainedDistinctDeletionPortSwap
    {M : RawIncidence} (first second : ODeletionSite M) :
    RetainedDistinctDeletionPort first second ≃
      RetainedDistinctDeletionPort second first where
  toFun port := ⟨port.1, port.2.2, port.2.1⟩
  invFun port := ⟨port.1, port.2.2, port.2.1⟩
  left_inv port := by apply Subtype.ext; rfl
  right_inv port := by apply Subtype.ext; rfl

private def compositePortEquivOfDistinctSecondStep
    {source middle target : MoleculeData}
    (deletedSite other : ODeletionSite source.incidence)
    (deletion : ODeletion source middle)
    (deletionSiteEq : deletion.site = deletedSite)
    (hatoms : deletedSite.atom ≠ other.atom)
    (next : ODeletion middle target)
    (siteEq : next.site =
      other.mapOfDistinctAtomDeletion deletion (by
        simpa only [deletionSiteEq] using hatoms)) :
    RetainedDistinctDeletionPort deletedSite other ≃
      target.incidence.Port where
  toFun port := by
    let sourcePort : RetainedODeletionPort deletion.site :=
      ⟨port.1, by simpa only [deletionSiteEq] using port.2.1⟩
    let middlePort := deletion.portEquiv sourcePort
    exact next.portEquiv ⟨middlePort, by
      intro mappedEq
      apply port.2.2
      have imageEq :
          deletion.atomEquiv
              ⟨source.incidence.portAtom port.1, by
                simpa only [deletionSiteEq] using port.2.1⟩ =
            deletion.atomEquiv
              ⟨other.atom, by
                simpa only [deletionSiteEq] using hatoms.symm⟩ :=
        (deletion.portAtom_map sourcePort).symm.trans
          (mappedEq.trans
            (distinctSecondStep_site_atom deletedSite other deletion
              deletionSiteEq hatoms next siteEq))
      exact congrArg Subtype.val (deletion.atomEquiv.injective imageEq)⟩
  invFun targetPort := by
    let middlePort : RetainedODeletionPort next.site :=
      next.portEquiv.symm targetPort
    let sourcePort : RetainedODeletionPort deletion.site :=
      deletion.portEquiv.symm middlePort.1
    refine ⟨sourcePort.1, ?_, ?_⟩
    · simpa only [deletionSiteEq] using sourcePort.2
    · intro sourceAtomEq
      apply middlePort.2
      calc
        middle.incidence.portAtom middlePort.1 =
            middle.incidence.portAtom (deletion.portEquiv sourcePort) := by
          rw [deletion.portEquiv.apply_symm_apply]
        _ = deletion.atomEquiv
            ⟨source.incidence.portAtom sourcePort.1, sourcePort.2⟩ :=
          deletion.portAtom_map sourcePort
        _ = deletion.atomEquiv
            ⟨other.atom, by
              simpa only [deletionSiteEq] using hatoms.symm⟩ := by
          apply congrArg deletion.atomEquiv
          exact Subtype.ext sourceAtomEq
        _ = next.site.atom :=
          (distinctSecondStep_site_atom deletedSite other deletion
            deletionSiteEq hatoms next siteEq).symm
  left_inv port := by
    apply Subtype.ext
    simp
  right_inv targetPort := by
    simp

private def ODeletionDistinctAtomSecondSteps.leftCompositePortEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    RetainedDistinctDeletionPort firstSite secondSite ≃
      steps.deleteSecond.target.incidence.Port :=
  compositePortEquivOfDistinctSecondStep firstSite secondSite
    steps.firstStep.deletion steps.firstStep.deletion_site hatoms
    steps.deleteSecond.deletion
    (steps.deleteSecond.deletion_site.trans
      steps.secondSiteAfterFirst_eq)

private def ODeletionDistinctAtomSecondSteps.rightCompositePortEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    RetainedDistinctDeletionPort firstSite secondSite ≃
      steps.deleteFirst.target.incidence.Port :=
  (retainedDistinctDeletionPortSwap firstSite secondSite).trans
    (compositePortEquivOfDistinctSecondStep secondSite firstSite
      steps.secondStep.deletion steps.secondStep.deletion_site hatoms.symm
      steps.deleteFirst.deletion
      (steps.deleteFirst.deletion_site.trans
        steps.firstSiteAfterSecond_eq))

/-- The exact edge-coherence boundary needed to lift the completed surgery
peak to an isomorphism of its final targets.  The generic constructor below
discharges the kernel field, leaving only composite edge-form equality. -/
structure ODeletionDistinctAtomFinalCoherence
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) : Prop where
  compositeEdgeMap_sameKernel : ∀ left right,
    steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap left) =
        steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap right) ↔
      steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap left) =
        steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap right)
  compositeEdgeForm_eq : ∀ edge,
    steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.target.incidence.edgeForm
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge))

/-- Once the two composite edge forms agree on source edges, the generic
kernel theorem supplies all remaining edge coherence. -/
theorem ODeletionDistinctAtomFinalCoherence.of_compositeEdgeForm_eq
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (edgeForms : ∀ edge,
      steps.deleteSecond.target.incidence.edgeForm
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap edge)) =
        steps.deleteFirst.target.incidence.edgeForm
          (steps.deleteFirst.deletion.edgeMap
            (steps.secondStep.deletion.edgeMap edge))) :
    ODeletionDistinctAtomFinalCoherence steps where
  compositeEdgeMap_sameKernel := steps.compositeEdgeMap_sameKernel
  compositeEdgeForm_eq := edgeForms

private noncomputable def quotientEquivOfSurjectiveMapsWithSameKernel
    {source firstTarget secondTarget : Type}
    (first : source → firstTarget) (second : source → secondTarget)
    (firstSurjective : Function.Surjective first)
    (secondSurjective : Function.Surjective second)
    (sameKernel : ∀ left right,
      first left = first right ↔ second left = second right) :
    firstTarget ≃ secondTarget := by
  classical
  let preimage : firstTarget → source := fun target ↦
    Classical.choose (firstSurjective target)
  have preimageSpec : ∀ target, first (preimage target) = target :=
    fun target ↦ Classical.choose_spec (firstSurjective target)
  refine Equiv.ofBijective (fun target ↦ second (preimage target)) ⟨?_, ?_⟩
  · intro left right equality
    have sourceEquality :
        first (preimage left) = first (preimage right) :=
      (sameKernel (preimage left) (preimage right)).mpr equality
    simpa only [preimageSpec] using sourceEquality
  · intro target
    rcases secondSurjective target with ⟨sourceValue, rfl⟩
    refine ⟨first sourceValue, ?_⟩
    exact (sameKernel (preimage (first sourceValue)) sourceValue).mp
      (preimageSpec (first sourceValue))

private theorem quotientEquivOfSurjectiveMapsWithSameKernel_map
    {source firstTarget secondTarget : Type}
    (first : source → firstTarget) (second : source → secondTarget)
    (firstSurjective : Function.Surjective first)
    (secondSurjective : Function.Surjective second)
    (sameKernel : ∀ left right,
      first left = first right ↔ second left = second right)
    (value : source) :
    quotientEquivOfSurjectiveMapsWithSameKernel first second
        firstSurjective secondSurjective sameKernel (first value) =
      second value := by
  classical
  change second (Classical.choose (firstSurjective (first value))) =
    second value
  exact (sameKernel
    (Classical.choose (firstSurjective (first value))) value).mp
      (Classical.choose_spec (firstSurjective (first value)))

private def ODeletionDistinctAtomSecondSteps.leftCompositeEdgeMap
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    source.incidence.Edge → steps.deleteSecond.target.incidence.Edge :=
  fun edge ↦ steps.deleteSecond.deletion.edgeMap
    (steps.firstStep.deletion.edgeMap edge)

private def ODeletionDistinctAtomSecondSteps.rightCompositeEdgeMap
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    source.incidence.Edge → steps.deleteFirst.target.incidence.Edge :=
  fun edge ↦ steps.deleteFirst.deletion.edgeMap
    (steps.secondStep.deletion.edgeMap edge)

private theorem ODeletionDistinctAtomSecondSteps.leftCompositeEdgeMap_surjective
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    Function.Surjective steps.leftCompositeEdgeMap :=
  steps.deleteSecond.deletion.edgeMap_surjective.comp
    steps.firstStep.deletion.edgeMap_surjective

private theorem ODeletionDistinctAtomSecondSteps.rightCompositeEdgeMap_surjective
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    Function.Surjective steps.rightCompositeEdgeMap :=
  steps.deleteFirst.deletion.edgeMap_surjective.comp
    steps.secondStep.deletion.edgeMap_surjective

private noncomputable def ODeletionDistinctAtomSecondSteps.finalEdgeEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps) :
    steps.deleteSecond.target.incidence.Edge ≃
      steps.deleteFirst.target.incidence.Edge :=
  quotientEquivOfSurjectiveMapsWithSameKernel
    steps.leftCompositeEdgeMap steps.rightCompositeEdgeMap
    steps.leftCompositeEdgeMap_surjective
    steps.rightCompositeEdgeMap_surjective
    coherence.compositeEdgeMap_sameKernel

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalEdgeEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (edge : source.incidence.Edge) :
    steps.finalEdgeEquiv coherence
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.deletion.edgeMap
        (steps.secondStep.deletion.edgeMap edge) :=
  quotientEquivOfSurjectiveMapsWithSameKernel_map
    steps.leftCompositeEdgeMap steps.rightCompositeEdgeMap
    steps.leftCompositeEdgeMap_surjective
    steps.rightCompositeEdgeMap_surjective
    coherence.compositeEdgeMap_sameKernel edge

private def ODeletionDistinctAtomSecondSteps.finalAtomEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    steps.deleteSecond.target.incidence.Atom ≃
      steps.deleteFirst.target.incidence.Atom :=
  steps.leftCompositeAtomEquiv.symm.trans steps.rightCompositeAtomEquiv

private def ODeletionDistinctAtomSecondSteps.finalPortEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    steps.deleteSecond.target.incidence.Port ≃
      steps.deleteFirst.target.incidence.Port :=
  steps.leftCompositePortEquiv.symm.trans steps.rightCompositePortEquiv

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalAtomEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (atom : RetainedDistinctDeletionAtom firstSite secondSite) :
    steps.finalAtomEquiv (steps.leftCompositeAtomEquiv atom) =
      steps.rightCompositeAtomEquiv atom := by
  simp [ODeletionDistinctAtomSecondSteps.finalAtomEquiv]

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalPortEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.finalPortEquiv (steps.leftCompositePortEquiv port) =
      steps.rightCompositePortEquiv port := by
  simp [ODeletionDistinctAtomSecondSteps.finalPortEquiv]

private theorem ODeletionDistinctAtomSecondSteps.leftCompositeAtomKind_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (atom : RetainedDistinctDeletionAtom firstSite secondSite) :
    steps.deleteSecond.target.incidence.atomKind
        (steps.leftCompositeAtomEquiv atom) =
      source.incidence.atomKind atom.1 := by
  change steps.deleteSecond.target.incidence.atomKind
      (steps.deleteSecond.deletion.atomEquiv ⟨
        steps.firstStep.deletion.atomEquiv ⟨atom.1, _⟩, _⟩) = _
  rw [steps.deleteSecond.deletion.atomKind_map,
    steps.firstStep.deletion.atomKind_map]

private theorem ODeletionDistinctAtomSecondSteps.rightCompositeAtomKind_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (atom : RetainedDistinctDeletionAtom firstSite secondSite) :
    steps.deleteFirst.target.incidence.atomKind
        (steps.rightCompositeAtomEquiv atom) =
      source.incidence.atomKind atom.1 := by
  change steps.deleteFirst.target.incidence.atomKind
      (steps.deleteFirst.deletion.atomEquiv ⟨
        steps.secondStep.deletion.atomEquiv ⟨atom.1, _⟩, _⟩) = _
  rw [steps.deleteFirst.deletion.atomKind_map,
    steps.secondStep.deletion.atomKind_map]

private theorem ODeletionDistinctAtomSecondSteps.leftCompositePortAtom_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.deleteSecond.target.incidence.portAtom
        (steps.leftCompositePortEquiv port) =
      steps.leftCompositeAtomEquiv
        ⟨source.incidence.portAtom port.1, port.2⟩ := by
  change steps.deleteSecond.target.incidence.portAtom
      (steps.deleteSecond.deletion.portEquiv ⟨
        steps.firstStep.deletion.portEquiv ⟨port.1, _⟩, _⟩) = _
  rw [steps.deleteSecond.deletion.portAtom_map]
  apply congrArg steps.deleteSecond.deletion.atomEquiv
  apply Subtype.ext
  exact steps.firstStep.deletion.portAtom_map ⟨port.1, by
    simpa only [steps.firstStep.deletion_site] using port.2.1⟩

private theorem ODeletionDistinctAtomSecondSteps.rightCompositePortAtom_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.deleteFirst.target.incidence.portAtom
        (steps.rightCompositePortEquiv port) =
      steps.rightCompositeAtomEquiv
        ⟨source.incidence.portAtom port.1, port.2⟩ := by
  change steps.deleteFirst.target.incidence.portAtom
      (steps.deleteFirst.deletion.portEquiv ⟨
        steps.secondStep.deletion.portEquiv ⟨port.1, _⟩, _⟩) = _
  rw [steps.deleteFirst.deletion.portAtom_map]
  apply congrArg steps.deleteFirst.deletion.atomEquiv
  apply Subtype.ext
  exact steps.secondStep.deletion.portAtom_map ⟨port.1, by
    simpa only [steps.secondStep.deletion_site] using port.2.2⟩

private theorem ODeletionDistinctAtomSecondSteps.leftCompositePortEdge_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.deleteSecond.target.incidence.portEdge
        (steps.leftCompositePortEquiv port) =
      steps.deleteSecond.deletion.edgeMap
        (steps.firstStep.deletion.edgeMap
          (source.incidence.portEdge port.1)) := by
  change steps.deleteSecond.target.incidence.portEdge
      (steps.deleteSecond.deletion.portEquiv ⟨
        steps.firstStep.deletion.portEquiv ⟨port.1, _⟩, _⟩) = _
  rw [steps.deleteSecond.deletion.portEdge_map,
    steps.firstStep.deletion.portEdge_map]

private theorem ODeletionDistinctAtomSecondSteps.rightCompositePortEdge_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.deleteFirst.target.incidence.portEdge
        (steps.rightCompositePortEquiv port) =
      steps.deleteFirst.deletion.edgeMap
        (steps.secondStep.deletion.edgeMap
          (source.incidence.portEdge port.1)) := by
  change steps.deleteFirst.target.incidence.portEdge
      (steps.deleteFirst.deletion.portEquiv ⟨
        steps.secondStep.deletion.portEquiv ⟨port.1, _⟩, _⟩) = _
  rw [steps.deleteFirst.deletion.portEdge_map,
    steps.secondStep.deletion.portEdge_map]

private theorem ODeletionDistinctAtomSecondSteps.leftCompositePortSide_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.deleteSecond.target.incidence.portSide
        (steps.leftCompositePortEquiv port) =
      source.incidence.portSide port.1 := by
  change steps.deleteSecond.target.incidence.portSide
      (steps.deleteSecond.deletion.portEquiv ⟨
        steps.firstStep.deletion.portEquiv ⟨port.1, _⟩, _⟩) = _
  rw [steps.deleteSecond.deletion.portSide_map,
    steps.firstStep.deletion.portSide_map]

private theorem ODeletionDistinctAtomSecondSteps.rightCompositePortSide_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (port : RetainedDistinctDeletionPort firstSite secondSite) :
    steps.deleteFirst.target.incidence.portSide
        (steps.rightCompositePortEquiv port) =
      source.incidence.portSide port.1 := by
  change steps.deleteFirst.target.incidence.portSide
      (steps.deleteFirst.deletion.portEquiv ⟨
        steps.secondStep.deletion.portEquiv ⟨port.1, _⟩, _⟩) = _
  rw [steps.deleteFirst.deletion.portSide_map,
    steps.secondStep.deletion.portSide_map]

private def ODeletionDistinctAtomSecondSteps.finalLineEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    steps.deleteSecond.target.incidence.Line ≃
      steps.deleteFirst.target.incidence.Line :=
  (steps.firstStep.deletion.lineEquiv.trans
      steps.deleteSecond.deletion.lineEquiv).symm.trans
    (steps.secondStep.deletion.lineEquiv.trans
      steps.deleteFirst.deletion.lineEquiv)

private def ODeletionDistinctAtomSecondSteps.finalLinkEquiv
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms) :
    steps.deleteSecond.target.incidence.Link ≃
      steps.deleteFirst.target.incidence.Link :=
  (steps.firstStep.deletion.linkEquiv.trans
      steps.deleteSecond.deletion.linkEquiv).symm.trans
    (steps.secondStep.deletion.linkEquiv.trans
      steps.deleteFirst.deletion.linkEquiv)

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalLineEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (line : source.incidence.Line) :
    steps.finalLineEquiv
        (steps.deleteSecond.deletion.lineEquiv
          (steps.firstStep.deletion.lineEquiv line)) =
      steps.deleteFirst.deletion.lineEquiv
        (steps.secondStep.deletion.lineEquiv line) := by
  simp [ODeletionDistinctAtomSecondSteps.finalLineEquiv]

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalLinkEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (link : source.incidence.Link) :
    steps.finalLinkEquiv
        (steps.deleteSecond.deletion.linkEquiv
          (steps.firstStep.deletion.linkEquiv link)) =
      steps.deleteFirst.deletion.linkEquiv
        (steps.secondStep.deletion.linkEquiv link) := by
  simp [ODeletionDistinctAtomSecondSteps.finalLinkEquiv]

private theorem ODeletionDistinctAtomSecondSteps.leftCompositeLineOfEdge_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (edge : source.incidence.Edge) :
    steps.deleteSecond.target.incidence.lineOfEdge
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteSecond.deletion.lineEquiv
        (steps.firstStep.deletion.lineEquiv
          (source.incidence.lineOfEdge edge)) := by
  rw [steps.deleteSecond.deletion.lineOfEdge_map,
    steps.firstStep.deletion.lineOfEdge_map]

private theorem ODeletionDistinctAtomSecondSteps.rightCompositeLineOfEdge_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (edge : source.incidence.Edge) :
    steps.deleteFirst.target.incidence.lineOfEdge
        (steps.deleteFirst.deletion.edgeMap
          (steps.secondStep.deletion.edgeMap edge)) =
      steps.deleteFirst.deletion.lineEquiv
        (steps.secondStep.deletion.lineEquiv
          (source.incidence.lineOfEdge edge)) := by
  rw [steps.deleteFirst.deletion.lineOfEdge_map,
    steps.secondStep.deletion.lineOfEdge_map]

/-! ## Composite layer maps -/

private theorem ODeletionDistinctAtomSecondSteps.leftCompositeAtomLayer_val
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (atom : RetainedDistinctDeletionAtom firstSite secondSite) :
    (steps.deleteSecond.target.layers.atomLayer
      (steps.leftCompositeAtomEquiv atom)).1 =
      (source.layers.atomLayer atom.1).1 := by
  change (steps.deleteSecond.target.layers.atomLayer
    (steps.deleteSecond.deletion.atomEquiv
      (retainedAtomForDistinctSecondStep firstSite secondSite
        steps.firstStep.deletion steps.firstStep.deletion_site hatoms
        steps.deleteSecond.deletion
        (steps.deleteSecond.deletion_site.trans
          steps.secondSiteAfterFirst_eq) atom))).1 = _
  calc
    _ = (steps.firstStep.target.layers.atomLayer
        (retainedAtomForDistinctSecondStep firstSite secondSite
          steps.firstStep.deletion steps.firstStep.deletion_site hatoms
          steps.deleteSecond.deletion
          (steps.deleteSecond.deletion_site.trans
            steps.secondSiteAfterFirst_eq) atom).1).1 := by
      have h := congrArg Subtype.val
        (steps.deleteSecond.deletion.atomLayer_map
          (retainedAtomForDistinctSecondStep firstSite secondSite
            steps.firstStep.deletion steps.firstStep.deletion_site hatoms
            steps.deleteSecond.deletion
            (steps.deleteSecond.deletion_site.trans
              steps.secondSiteAfterFirst_eq) atom))
      simpa only [AtomLayer.val_cast] using h
    _ = (steps.firstStep.target.layers.atomLayer
        (steps.firstStep.deletion.atomEquiv
          ⟨atom.1, by
            simpa only [steps.firstStep.deletion_site] using atom.2.1⟩)).1 := by
      rw [retainedAtomForDistinctSecondStep_val]
    _ = (source.layers.atomLayer atom.1).1 := by
      have h := congrArg Subtype.val
        (steps.firstStep.deletion.atomLayer_map
          ⟨atom.1, by
            simpa only [steps.firstStep.deletion_site] using atom.2.1⟩)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionDistinctAtomSecondSteps.rightCompositeAtomLayer_val
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (atom : RetainedDistinctDeletionAtom firstSite secondSite) :
    (steps.deleteFirst.target.layers.atomLayer
      (steps.rightCompositeAtomEquiv atom)).1 =
      (source.layers.atomLayer atom.1).1 := by
  change (steps.deleteFirst.target.layers.atomLayer
    (steps.deleteFirst.deletion.atomEquiv
      (retainedAtomForDistinctSecondStep secondSite firstSite
        steps.secondStep.deletion steps.secondStep.deletion_site hatoms.symm
        steps.deleteFirst.deletion
        (steps.deleteFirst.deletion_site.trans
          steps.firstSiteAfterSecond_eq)
        (retainedDistinctDeletionAtomSwap firstSite secondSite atom)))).1 = _
  calc
    _ = (steps.secondStep.target.layers.atomLayer
        (retainedAtomForDistinctSecondStep secondSite firstSite
          steps.secondStep.deletion steps.secondStep.deletion_site hatoms.symm
          steps.deleteFirst.deletion
          (steps.deleteFirst.deletion_site.trans
            steps.firstSiteAfterSecond_eq)
          (retainedDistinctDeletionAtomSwap firstSite secondSite atom)).1).1 := by
      have h := congrArg Subtype.val
        (steps.deleteFirst.deletion.atomLayer_map
          (retainedAtomForDistinctSecondStep secondSite firstSite
            steps.secondStep.deletion steps.secondStep.deletion_site
            hatoms.symm steps.deleteFirst.deletion
            (steps.deleteFirst.deletion_site.trans
              steps.firstSiteAfterSecond_eq)
            (retainedDistinctDeletionAtomSwap firstSite secondSite atom)))
      simpa only [AtomLayer.val_cast] using h
    _ = (steps.secondStep.target.layers.atomLayer
        (steps.secondStep.deletion.atomEquiv
          ⟨atom.1, by
            simpa only [steps.secondStep.deletion_site] using atom.2.2⟩)).1 := by
      rw [retainedAtomForDistinctSecondStep_val]
      apply congrArg (fun targetAtom ↦
        (steps.secondStep.target.layers.atomLayer targetAtom).1)
      apply congrArg steps.secondStep.deletion.atomEquiv
      apply Subtype.ext
      rfl
    _ = (source.layers.atomLayer atom.1).1 := by
      have h := congrArg Subtype.val
        (steps.secondStep.deletion.atomLayer_map
          ⟨atom.1, by
            simpa only [steps.secondStep.deletion_site] using atom.2.2⟩)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionDistinctAtomSecondSteps.leftCompositeStartLayer_val
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (line : source.incidence.Line) :
    (steps.deleteSecond.target.layers.startLayer
      (steps.deleteSecond.deletion.lineEquiv
        (steps.firstStep.deletion.lineEquiv line))).1 =
      (source.layers.startLayer line).1 := by
  calc
    _ = (steps.firstStep.target.layers.startLayer
        (steps.firstStep.deletion.lineEquiv line)).1 := by
      have h := congrArg Subtype.val
        (steps.deleteSecond.deletion.startLayer_map
          (steps.firstStep.deletion.lineEquiv line))
      simpa only [AtomLayer.val_cast] using h
    _ = (source.layers.startLayer line).1 := by
      have h := congrArg Subtype.val
        (steps.firstStep.deletion.startLayer_map line)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionDistinctAtomSecondSteps.rightCompositeStartLayer_val
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (line : source.incidence.Line) :
    (steps.deleteFirst.target.layers.startLayer
      (steps.deleteFirst.deletion.lineEquiv
        (steps.secondStep.deletion.lineEquiv line))).1 =
      (source.layers.startLayer line).1 := by
  calc
    _ = (steps.secondStep.target.layers.startLayer
        (steps.secondStep.deletion.lineEquiv line)).1 := by
      have h := congrArg Subtype.val
        (steps.deleteFirst.deletion.startLayer_map
          (steps.secondStep.deletion.lineEquiv line))
      simpa only [AtomLayer.val_cast] using h
    _ = (source.layers.startLayer line).1 := by
      have h := congrArg Subtype.val
        (steps.secondStep.deletion.startLayer_map line)
      simpa only [AtomLayer.val_cast] using h

private theorem ODeletionDistinctAtomSecondSteps.leftCompositeFinishLayer_code
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (line : source.incidence.Line) :
    FinishLayer.exactCode
      (steps.deleteSecond.target.layers.finishLayer
        (steps.deleteSecond.deletion.lineEquiv
          (steps.firstStep.deletion.lineEquiv line))) =
      FinishLayer.exactCode (source.layers.finishLayer line) := by
  calc
    _ = FinishLayer.exactCode
        (steps.firstStep.target.layers.finishLayer
          (steps.firstStep.deletion.lineEquiv line)) := by
      have h := congrArg FinishLayer.exactCode
        (steps.deleteSecond.deletion.finishLayer_map
          (steps.firstStep.deletion.lineEquiv line))
      simpa only [FinishLayer.exactCode_cast] using h
    _ = FinishLayer.exactCode (source.layers.finishLayer line) := by
      have h := congrArg FinishLayer.exactCode
        (steps.firstStep.deletion.finishLayer_map line)
      simpa only [FinishLayer.exactCode_cast] using h

private theorem ODeletionDistinctAtomSecondSteps.rightCompositeFinishLayer_code
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (line : source.incidence.Line) :
    FinishLayer.exactCode
      (steps.deleteFirst.target.layers.finishLayer
        (steps.deleteFirst.deletion.lineEquiv
          (steps.secondStep.deletion.lineEquiv line))) =
      FinishLayer.exactCode (source.layers.finishLayer line) := by
  calc
    _ = FinishLayer.exactCode
        (steps.secondStep.target.layers.finishLayer
          (steps.secondStep.deletion.lineEquiv line)) := by
      have h := congrArg FinishLayer.exactCode
        (steps.deleteFirst.deletion.finishLayer_map
          (steps.secondStep.deletion.lineEquiv line))
      simpa only [FinishLayer.exactCode_cast] using h
    _ = FinishLayer.exactCode (source.layers.finishLayer line) := by
      have h := congrArg FinishLayer.exactCode
        (steps.secondStep.deletion.finishLayer_map line)
      simpa only [FinishLayer.exactCode_cast] using h

/-! ## Exact comparison of the final incidence data -/

private noncomputable def ODeletionDistinctAtomSecondSteps.finalIncidenceIso
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps) :
    RawIncidenceIso steps.deleteSecond.target.incidence
      steps.deleteFirst.target.incidence where
  atomEquiv := steps.finalAtomEquiv
  edgeEquiv := steps.finalEdgeEquiv coherence
  portEquiv := steps.finalPortEquiv
  lineEquiv := steps.finalLineEquiv
  linkEquiv := steps.finalLinkEquiv
  atomKind_map atom := by
    rcases steps.leftCompositeAtomEquiv.surjective atom with
      ⟨sourceAtom, rfl⟩
    rw [steps.finalAtomEquiv_composite_map]
    exact (steps.rightCompositeAtomKind_map sourceAtom).trans
      (steps.leftCompositeAtomKind_map sourceAtom).symm
  edgeForm_map edge := by
    rcases steps.leftCompositeEdgeMap_surjective edge with
      ⟨sourceEdge, rfl⟩
    change steps.deleteFirst.target.incidence.edgeForm
        (steps.finalEdgeEquiv coherence
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap sourceEdge))) =
      steps.deleteSecond.target.incidence.edgeForm
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap sourceEdge))
    rw [steps.finalEdgeEquiv_composite_map]
    exact (coherence.compositeEdgeForm_eq sourceEdge).symm
  portEdge_map port := by
    rcases steps.leftCompositePortEquiv.surjective port with
      ⟨sourcePort, rfl⟩
    rw [steps.finalPortEquiv_composite_map,
      steps.rightCompositePortEdge_map,
      steps.leftCompositePortEdge_map,
      steps.finalEdgeEquiv_composite_map]
  portAtom_map port := by
    rcases steps.leftCompositePortEquiv.surjective port with
      ⟨sourcePort, rfl⟩
    rw [steps.finalPortEquiv_composite_map,
      steps.rightCompositePortAtom_map,
      steps.leftCompositePortAtom_map,
      steps.finalAtomEquiv_composite_map]
  portSide_map port := by
    rcases steps.leftCompositePortEquiv.surjective port with
      ⟨sourcePort, rfl⟩
    rw [steps.finalPortEquiv_composite_map,
      steps.rightCompositePortSide_map,
      steps.leftCompositePortSide_map]
  lineOfEdge_map edge := by
    rcases steps.leftCompositeEdgeMap_surjective edge with
      ⟨sourceEdge, rfl⟩
    change steps.deleteFirst.target.incidence.lineOfEdge
        (steps.finalEdgeEquiv coherence
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap sourceEdge))) =
      steps.finalLineEquiv
        (steps.deleteSecond.target.incidence.lineOfEdge
          (steps.deleteSecond.deletion.edgeMap
            (steps.firstStep.deletion.edgeMap sourceEdge)))
    rw [steps.finalEdgeEquiv_composite_map,
      steps.rightCompositeLineOfEdge_map,
      steps.leftCompositeLineOfEdge_map,
      steps.finalLineEquiv_composite_map]

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalIncidenceIso_bottomEnd_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (endEdge : source.incidence.BottomEnd) :
    (steps.finalIncidenceIso coherence).bottomEndEquiv
        (steps.deleteSecond.deletion.bottomEndEquiv
          (steps.firstStep.deletion.bottomEndEquiv endEdge)) =
      steps.deleteFirst.deletion.bottomEndEquiv
        (steps.secondStep.deletion.bottomEndEquiv endEdge) := by
  apply Subtype.ext
  change steps.finalEdgeEquiv coherence
      (steps.deleteSecond.deletion.bottomEndEquiv
        (steps.firstStep.deletion.bottomEndEquiv endEdge)).1 =
    (steps.deleteFirst.deletion.bottomEndEquiv
      (steps.secondStep.deletion.bottomEndEquiv endEdge)).1
  rw [steps.deleteSecond.deletion.bottomEndEquiv_edge,
    steps.firstStep.deletion.bottomEndEquiv_edge,
    steps.deleteFirst.deletion.bottomEndEquiv_edge,
    steps.secondStep.deletion.bottomEndEquiv_edge,
    steps.finalEdgeEquiv_composite_map]

@[simp] private theorem
    ODeletionDistinctAtomSecondSteps.finalIncidenceIso_topEnd_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (endEdge : source.incidence.TopEnd) :
    (steps.finalIncidenceIso coherence).topEndEquiv
        (steps.deleteSecond.deletion.topEndEquiv
          (steps.firstStep.deletion.topEndEquiv endEdge)) =
      steps.deleteFirst.deletion.topEndEquiv
        (steps.secondStep.deletion.topEndEquiv endEdge) := by
  apply Subtype.ext
  change steps.finalEdgeEquiv coherence
      (steps.deleteSecond.deletion.topEndEquiv
        (steps.firstStep.deletion.topEndEquiv endEdge)).1 =
    (steps.deleteFirst.deletion.topEndEquiv
      (steps.secondStep.deletion.topEndEquiv endEdge)).1
  rw [steps.deleteSecond.deletion.topEndEquiv_edge,
    steps.firstStep.deletion.topEndEquiv_edge,
    steps.deleteFirst.deletion.topEndEquiv_edge,
    steps.secondStep.deletion.topEndEquiv_edge,
    steps.finalEdgeEquiv_composite_map]

/-- Exact final-target comparison for either order of two distinct-atom
O-deletions, assuming only composite edge-form coherence. -/
noncomputable def ODeletionDistinctAtomSecondSteps.finalTargetIso
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps) :
    MoleculeDataIso steps.deleteSecond.target steps.deleteFirst.target where
  incidenceIso := steps.finalIncidenceIso coherence
  bounds_eq :=
    (steps.firstStep.deletion.bounds_eq.trans
      steps.deleteSecond.deletion.bounds_eq).symm.trans
      (steps.secondStep.deletion.bounds_eq.trans
        steps.deleteFirst.deletion.bounds_eq)
  atomLayer_map atom := by
    rcases steps.leftCompositeAtomEquiv.surjective atom with
      ⟨sourceAtom, rfl⟩
    change (steps.deleteFirst.target.layers.atomLayer
        (steps.finalAtomEquiv
          (steps.leftCompositeAtomEquiv sourceAtom))).1 =
      (steps.deleteSecond.target.layers.atomLayer
        (steps.leftCompositeAtomEquiv sourceAtom)).1
    rw [steps.finalAtomEquiv_composite_map]
    exact (steps.rightCompositeAtomLayer_val sourceAtom).trans
      (steps.leftCompositeAtomLayer_val sourceAtom).symm
  startLayer_map line := by
    rcases (steps.firstStep.deletion.lineEquiv.trans
      steps.deleteSecond.deletion.lineEquiv).surjective line with
      ⟨sourceLine, rfl⟩
    change (steps.deleteFirst.target.layers.startLayer
        (steps.finalLineEquiv
          (steps.deleteSecond.deletion.lineEquiv
            (steps.firstStep.deletion.lineEquiv sourceLine)))).1 =
      (steps.deleteSecond.target.layers.startLayer
        (steps.deleteSecond.deletion.lineEquiv
          (steps.firstStep.deletion.lineEquiv sourceLine))).1
    rw [steps.finalLineEquiv_composite_map]
    exact (steps.rightCompositeStartLayer_val sourceLine).trans
      (steps.leftCompositeStartLayer_val sourceLine).symm
  finishLayer_map line := by
    rcases (steps.firstStep.deletion.lineEquiv.trans
      steps.deleteSecond.deletion.lineEquiv).surjective line with
      ⟨sourceLine, rfl⟩
    change FinishLayer.exactCode
        (steps.deleteFirst.target.layers.finishLayer
          (steps.finalLineEquiv
            (steps.deleteSecond.deletion.lineEquiv
              (steps.firstStep.deletion.lineEquiv sourceLine)))) =
      FinishLayer.exactCode
        (steps.deleteSecond.target.layers.finishLayer
          (steps.deleteSecond.deletion.lineEquiv
            (steps.firstStep.deletion.lineEquiv sourceLine)))
    rw [steps.finalLineEquiv_composite_map]
    exact (steps.rightCompositeFinishLayer_code sourceLine).trans
      (steps.leftCompositeFinishLayer_code sourceLine).symm
  linkEnds_map link := by
    rcases (steps.firstStep.deletion.linkEquiv.trans
      steps.deleteSecond.deletion.linkEquiv).surjective link with
      ⟨sourceLink, rfl⟩
    change steps.deleteFirst.target.links.linkEnds
        (steps.finalLinkEquiv
          (steps.deleteSecond.deletion.linkEquiv
            (steps.firstStep.deletion.linkEquiv sourceLink))) =
      Sym2.map (steps.finalIncidenceIso coherence).bottomEndEquiv
        (steps.deleteSecond.target.links.linkEnds
          (steps.deleteSecond.deletion.linkEquiv
            (steps.firstStep.deletion.linkEquiv sourceLink)))
    rw [steps.finalLinkEquiv_composite_map,
      steps.deleteFirst.deletion.linkEnds_map,
      steps.secondStep.deletion.linkEnds_map,
      steps.deleteSecond.deletion.linkEnds_map,
      steps.firstStep.deletion.linkEnds_map]
    induction source.links.linkEnds sourceLink using Sym2.inductionOn with
    | _ firstEnd secondEnd => simp

/-! ## Public composite-map readouts -/

/-- The final-target isomorphism commutes with both composite edge maps. -/
@[simp] theorem
    ODeletionDistinctAtomSecondSteps.finalTargetIso_edgeEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (edge : source.incidence.Edge) :
    (steps.finalTargetIso coherence).incidenceIso.edgeEquiv
        (steps.deleteSecond.deletion.edgeMap
          (steps.firstStep.deletion.edgeMap edge)) =
      steps.deleteFirst.deletion.edgeMap
        (steps.secondStep.deletion.edgeMap edge) :=
  steps.finalEdgeEquiv_composite_map coherence edge

/-- The final-target isomorphism commutes with both composite line maps. -/
@[simp] theorem
    ODeletionDistinctAtomSecondSteps.finalTargetIso_lineEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (line : source.incidence.Line) :
    (steps.finalTargetIso coherence).incidenceIso.lineEquiv
        (steps.deleteSecond.deletion.lineEquiv
          (steps.firstStep.deletion.lineEquiv line)) =
      steps.deleteFirst.deletion.lineEquiv
        (steps.secondStep.deletion.lineEquiv line) :=
  steps.finalLineEquiv_composite_map line

/-- The final-target isomorphism commutes with both composite link maps. -/
@[simp] theorem
    ODeletionDistinctAtomSecondSteps.finalTargetIso_linkEquiv_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (link : source.incidence.Link) :
    (steps.finalTargetIso coherence).incidenceIso.linkEquiv
        (steps.deleteSecond.deletion.linkEquiv
          (steps.firstStep.deletion.linkEquiv link)) =
      steps.deleteFirst.deletion.linkEquiv
        (steps.secondStep.deletion.linkEquiv link) :=
  steps.finalLinkEquiv_composite_map link

/-- The final-target isomorphism commutes with both composite bottom-end
maps. -/
@[simp] theorem
    ODeletionDistinctAtomSecondSteps.finalTargetIso_bottomEnd_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (endEdge : source.incidence.BottomEnd) :
    (steps.finalTargetIso coherence).incidenceIso.bottomEndEquiv
        (steps.deleteSecond.deletion.bottomEndEquiv
          (steps.firstStep.deletion.bottomEndEquiv endEdge)) =
      steps.deleteFirst.deletion.bottomEndEquiv
        (steps.secondStep.deletion.bottomEndEquiv endEdge) :=
  steps.finalIncidenceIso_bottomEnd_composite_map coherence endEdge

/-- The final-target isomorphism commutes with both composite top-end maps. -/
@[simp] theorem
    ODeletionDistinctAtomSecondSteps.finalTargetIso_topEnd_composite_map
    {source : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (endEdge : source.incidence.TopEnd) :
    (steps.finalTargetIso coherence).incidenceIso.topEndEquiv
        (steps.deleteSecond.deletion.topEndEquiv
          (steps.firstStep.deletion.topEndEquiv endEdge)) =
      steps.deleteFirst.deletion.topEndEquiv
        (steps.secondStep.deletion.topEndEquiv endEdge) :=
  steps.finalIncidenceIso_topEnd_composite_map coherence endEdge

/-! ## Line-coherent completion of the local peak -/

/-- Distinct-atom second steps with coherent final edge forms form a
line-coherent terminal diamond as soon as the left double-deletion target is
supplied with one terminal completion. -/
noncomputable def
    ODeletionLineCoherentTerminalDiamondWitness.of_distinct_atom_second_steps
    {source normal : MoleculeData}
    {firstSite secondSite : ODeletionSite source.incidence}
    {hatoms : firstSite.atom ≠ secondSite.atom}
    (steps : ODeletionDistinctAtomSecondSteps
      source firstSite secondSite hatoms)
    (coherence : ODeletionDistinctAtomFinalCoherence steps)
    (completion : AllODeletion steps.deleteSecond.target normal) :
    ODeletionLineCoherentTerminalDiamondWitness
      steps.firstStep.deletion steps.secondStep.deletion := by
  cases completion with
  | done data wellFormed isCMolecule =>
      let finalIso := steps.finalTargetIso coherence
      exact {
        leftNormal := steps.deleteSecond.target
        rightNormal := steps.deleteFirst.target
        leftCompletion := AllODeletion.step steps.deleteSecond.deletion
          (AllODeletion.done steps.deleteSecond.target wellFormed isCMolecule)
        rightCompletion := AllODeletion.step steps.deleteFirst.deletion
          (AllODeletion.done steps.deleteFirst.target
            (finalIso.wellFormed wellFormed)
            (finalIso.incidenceIso.isCMolecule isCMolecule))
        targetIso := finalIso
        lineEquiv_map := by
          intro line
          exact steps.finalTargetIso_lineEquiv_composite_map coherence line
      }
  | @step _ middle _ next rest =>
      let finalIso := steps.finalTargetIso coherence
      let transportedNext := next.precomposeSourceIso finalIso
      exact {
        leftNormal := normal
        rightNormal := normal
        leftCompletion := AllODeletion.step steps.deleteSecond.deletion
          (AllODeletion.step next rest)
        rightCompletion := AllODeletion.step steps.deleteFirst.deletion
          (AllODeletion.step transportedNext rest)
        targetIso := MoleculeDataIso.refl normal
        lineEquiv_map := by
          intro line
          change rest.lineEquiv
              (next.lineEquiv
                (steps.deleteSecond.deletion.lineEquiv
                  (steps.firstStep.deletion.lineEquiv line))) =
            rest.lineEquiv
              (transportedNext.lineEquiv
                (steps.deleteFirst.deletion.lineEquiv
                  (steps.secondStep.deletion.lineEquiv line)))
          apply congrArg rest.lineEquiv
          rw [ODeletion.precomposeSourceIso_lineEquiv_apply]
          apply congrArg next.lineEquiv
          apply finalIso.incidenceIso.lineEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact steps.finalTargetIso_lineEquiv_composite_map coherence line
      }

end

end Boltzmann.Molecule
