module

public import Boltzmann.Molecule.AllODeletionSourceIsoTransport
public import Boltzmann.HardSphere.AllODeletionIteratedComponentSelection
public import Boltzmann.Molecule.ODeletionInsideComponentRestriction

/-!
# Localizing an actual complete O-deletion to a whole component union

An actual global deletion chain induces an actual complete deletion from
the canonical restriction to any original component union. Its terminal
molecule is fully isomorphic to the canonical restriction of the given
global terminal molecule to the iterated exact target selection.

Inside steps restrict the actual surgery, with its original four-edge
fibers. Outside steps preserve the entire restriction by the proved full
data isomorphism and transport the remaining local chain through that
isomorphism. No equality of isomorphic molecule data is asserted. The
terminal isomorphism commutes with the actual global line map after both
canonical restriction readers. Empty unions and zero-step chains require
no exceptions or additional hypotheses.

This is an actual surgery-chain square, not an identification of any
prescribed dynamics, collision oracle, or truncated-flow order factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical ComponentRestrictionConstruction

noncomputable section

/-- A genuine component restriction of a C-molecule is itself C-only. -/
theorem ComponentRestrictionRealization.target_isCMolecule
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (isCMolecule : source.IsCMolecule) : target.IsCMolecule := by
  intro atom
  obtain ⟨retained, rfl⟩ := restriction.atomEquiv.surjective atom
  exact (restriction.atomKind_map retained).trans (isCMolecule retained.1)

namespace AllODeletion

/-- An actual local complete chain and a full terminal isomorphism, with
the exact ambient line reader for the supplied global chain. -/
structure ComponentRestrictionChainWitness
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent) where
  localTarget : MoleculeData
  localDeletion : AllODeletion
    (componentRestrictionData source deletion.source_wellFormed components) localTarget
  targetIso : MoleculeDataIso localTarget
    (componentRestrictionData target deletion.target_wellFormed
      (deletion.selectedComponentSet components))
  line_source : ∀ line :
      (componentRestrictionData source deletion.source_wellFormed components).incidence.Line,
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).lineEquiv.symm
      (targetIso.incidenceIso.lineEquiv (localDeletion.lineEquiv line))).1 =
      deletion.lineEquiv
        ((canonicalComponentRestrictionRealization deletion.source_wellFormed
          components).lineEquiv.symm line).1

/-- Construct the complete local chain by the actual inside/outside
dichotomy for each supplied deletion. No normalization existence premise
or independent local chain is assumed. -/
def componentRestrictionChain
    {source target : MoleculeData} (deletion : AllODeletion source target) :
    ∀ components : Finset source.incidence.MoleculeComponent,
      ComponentRestrictionChainWitness deletion components := by
  induction deletion with
  | done data wellFormed isCMolecule =>
      intro components
      let restriction := canonicalComponentRestrictionRealization wellFormed components
      exact {
        localTarget := componentRestrictionData data wellFormed components
        localDeletion := AllODeletion.done _ restriction.targetWellFormed
          (restriction.target_isCMolecule isCMolecule)
        targetIso := MoleculeDataIso.refl _
        line_source := fun _ => rfl
      }
  | @step source middle target first rest ih =>
      intro components
      let tail := ih (first.selectedTargetComponents components)
      by_cases hselected : source.AtomInMoleculeComponents components first.site.atom
      · let localFirst := ODeletion.InsideRestriction.deletionCertificate
          first components hselected
        exact {
          localTarget := tail.localTarget
          localDeletion := AllODeletion.step localFirst tail.localDeletion
          targetIso := tail.targetIso
          line_source := by
            intro line
            exact (tail.line_source (localFirst.lineEquiv line)).trans
              (congrArg rest.lineEquiv
                (ODeletion.InsideRestriction.deletionCertificate_line_source
                  first components hselected line))
        }
      · let stepIso := first.componentRestrictionDataIsoOfSiteNotSelected
          components hselected
        let moved := transportSourceIso stepIso tail.localDeletion
        exact {
          localTarget := moved.transportedTarget
          localDeletion := moved.transported
          targetIso := moved.targetIso.trans tail.targetIso
          line_source := by
            intro line
            change ((canonicalComponentRestrictionRealization rest.target_wellFormed
                (rest.selectedComponentSet (first.selectedTargetComponents components)
                )).lineEquiv.symm
              (tail.targetIso.incidenceIso.lineEquiv
                (moved.targetIso.incidenceIso.lineEquiv
                  (moved.transported.lineEquiv line)))).1 =
                rest.lineEquiv (first.lineEquiv
                  ((canonicalComponentRestrictionRealization first.sourceWellFormed
                    components).lineEquiv.symm line).1)
            rw [moved.lineEquiv_map]
            exact (tail.line_source (stepIso.incidenceIso.lineEquiv line)).trans
              (congrArg rest.lineEquiv
                (first.componentRestrictionDataIsoOfSiteNotSelected_line_source
                  components hselected line))
        }

/-- Exact ambient line identity of the constructed complete local chain. -/
theorem componentRestrictionChain_line_source
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (line : (componentRestrictionData source deletion.source_wellFormed
      components).incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).lineEquiv.symm
      ((deletion.componentRestrictionChain components).targetIso.incidenceIso.lineEquiv
        ((deletion.componentRestrictionChain components).localDeletion.lineEquiv line))).1 =
      deletion.lineEquiv
        ((canonicalComponentRestrictionRealization deletion.source_wellFormed
          components).lineEquiv.symm line).1 :=
  (deletion.componentRestrictionChain components).line_source line

end AllODeletion

end

end Boltzmann.Molecule
