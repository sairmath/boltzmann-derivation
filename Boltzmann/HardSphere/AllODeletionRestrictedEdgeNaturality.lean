module

public import Boltzmann.HardSphere.AllODeletionRestrictedNormalFormComparison
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection

/-!
# Exact raw-edge ancestry for the existing restricted deletion comparison

The complete local chain and terminal comparison are the already constructed
ones. Their actual raw-edge maps commute with the canonical source and target
restriction decoders. The proof follows the same inside/outside surgery
branches: an inside step uses its genuine restricted deletion; an outside
step uses the genuine restriction isomorphism and source-isomorphism transport.

For an independently supplied local deletion, the SAME chosen normal-form
witness used by `restrictedNormalFormComparison` has the required edge law.
This is the previously proved `AllODeletionIsoNormalFormWitness.edgeMap_natural`:
its proof identifies terminal edges through exact C-skeleton transport and
certified bottom-to-top positions. Line ownership alone is not used as an
edge-identity principle, and no replacement normal-form choice is made.

The edge map remains the actual generally noninjective complete-deletion map.
No inverse raw-edge map, extra coherence hypothesis, prescribed-flow identity,
or truncated-flow compatibility is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical ComponentRestrictionConstruction Boltzmann.HardSphere

noncomputable section

namespace AllODeletion

/-- The existing source-isomorphism transport commutes with actual complete
deletion edge maps, including its genuine zero-step terminal isomorphism. -/
theorem transportSourceIso_edgeMap
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) (edge : source.incidence.Edge) :
    (transportSourceIso sourceIso deletion).targetIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap
          (transportSourceIso sourceIso deletion).transported edge) =
      definition57AllODeletionEdgeMap deletion (sourceIso.incidenceIso.edgeEquiv edge) := by
  cases deletion with
  | done => rfl
  | @step _ middle _ first rest =>
      change definition57AllODeletionEdgeMap rest
          ((first.precomposeSourceIso sourceIso.symm).edgeMap edge) =
        definition57AllODeletionEdgeMap rest
          (first.edgeMap (sourceIso.incidenceIso.edgeEquiv edge))
      rfl

/-- The already constructed component-local chain has the original global
edge ancestry after decoding both actual canonical restrictions. No new
local chain or terminal isomorphism is selected. -/
theorem componentRestrictionChain_edge_source
    {source target : MoleculeData} (deletion : AllODeletion source target) :
    ∀ (components : Finset source.incidence.MoleculeComponent)
      (edge : (componentRestrictionData source deletion.source_wellFormed
        components).incidence.Edge),
      ((canonicalComponentRestrictionRealization deletion.target_wellFormed
          (deletion.selectedComponentSet components)).edgeEquiv.symm
        ((deletion.componentRestrictionChain components).targetIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap
            (deletion.componentRestrictionChain components).localDeletion edge))).1 =
        definition57AllODeletionEdgeMap deletion
          ((canonicalComponentRestrictionRealization deletion.source_wellFormed
            components).edgeEquiv.symm edge).1 := by
  induction deletion with
  | done data wellFormed isCMolecule =>
      intro components edge
      rfl
  | @step source middle target first rest ih =>
      intro components edge
      let tail := rest.componentRestrictionChain (first.selectedTargetComponents components)
      let read (witness : ComponentRestrictionChainWitness (AllODeletion.step first rest)
          components) : target.incidence.Edge :=
        ((canonicalComponentRestrictionRealization rest.target_wellFormed
          (rest.selectedComponentSet (first.selectedTargetComponents components))).edgeEquiv.symm
          (witness.targetIso.incidenceIso.edgeEquiv
            (definition57AllODeletionEdgeMap witness.localDeletion edge))).1
      change read ((AllODeletion.step first rest).componentRestrictionChain components) = _
      by_cases hselected : source.AtomInMoleculeComponents components first.site.atom
      · let localFirst := ODeletion.InsideRestriction.deletionCertificate
          first components hselected
        dsimp only [componentRestrictionChain]
        rw [dite_eq_left hselected]
        change ((canonicalComponentRestrictionRealization rest.target_wellFormed
            (rest.selectedComponentSet (first.selectedTargetComponents components))
          ).edgeEquiv.symm
          (tail.targetIso.incidenceIso.edgeEquiv
            (definition57AllODeletionEdgeMap tail.localDeletion
              (localFirst.edgeMap edge)))).1 =
          definition57AllODeletionEdgeMap rest
            (first.edgeMap ((canonicalComponentRestrictionRealization first.sourceWellFormed
              components).edgeEquiv.symm edge).1)
        exact (ih (first.selectedTargetComponents components) (localFirst.edgeMap edge)).trans
          (congrArg (definition57AllODeletionEdgeMap rest)
            (ODeletion.InsideRestriction.deletionCertificate_edge_source
              first components hselected edge))
      · let stepIso := first.componentRestrictionDataIsoOfSiteNotSelected components hselected
        let moved := transportSourceIso stepIso tail.localDeletion
        dsimp only [componentRestrictionChain]
        rw [dite_eq_right hselected]
        change ((canonicalComponentRestrictionRealization rest.target_wellFormed
            (rest.selectedComponentSet (first.selectedTargetComponents components))
          ).edgeEquiv.symm
          (tail.targetIso.incidenceIso.edgeEquiv
            (moved.targetIso.incidenceIso.edgeEquiv
              (definition57AllODeletionEdgeMap moved.transported edge)))).1 =
          definition57AllODeletionEdgeMap rest
            (first.edgeMap ((canonicalComponentRestrictionRealization first.sourceWellFormed
              components).edgeEquiv.symm edge).1)
        rw [transportSourceIso_edgeMap]
        exact (ih (first.selectedTargetComponents components)
          (stepIso.incidenceIso.edgeEquiv edge)).trans
          (congrArg (definition57AllODeletionEdgeMap rest)
            (first.componentRestrictionDataIsoOfSiteNotSelected_edge_source
              components hselected edge))

/-- The SAME independently chosen local terminal comparison preserves every
original source raw-edge ancestry, through the actual deletion maps and
canonical restriction decoders. The normal-form edge law is proved, not
added as a hypothesis. -/
theorem restrictedNormalFormComparison_source_edge
    {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (componentRestrictionData source deletion.source_wellFormed components) localTarget)
    (edge : (componentRestrictionData source deletion.source_wellFormed
      components).incidence.Edge) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).edgeEquiv.symm
      ((deletion.restrictedNormalFormComparison components localDeletion).incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap localDeletion edge))).1 =
      definition57AllODeletionEdgeMap deletion
        ((canonicalComponentRestrictionRealization deletion.source_wellFormed
          components).edgeEquiv.symm edge).1 := by
  let constructed := deletion.componentRestrictionChain components
  let comparison := Classical.choice
    (allODeletionIsoNormalFormCriterion_proved
      (MoleculeDataIso.refl _) localDeletion constructed.localDeletion)
  change ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      (deletion.selectedComponentSet components)).edgeEquiv.symm
    (constructed.targetIso.incidenceIso.edgeEquiv
      (comparison.targetIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap localDeletion edge)))).1 = _
  rw [Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.edgeMap_natural
    (MoleculeDataIso.refl _) localDeletion constructed.localDeletion comparison edge]
  exact deletion.componentRestrictionChain_edge_source components edge

end AllODeletion

end

end Boltzmann.Molecule
