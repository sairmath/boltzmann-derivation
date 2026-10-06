module

public import Boltzmann.HardSphere.AllODeletionComponentRestrictionChain
public import Boltzmann.Molecule.ODeletionGlobalConfluence

/-!
# Comparing an independent restricted deletion with the global restriction

An independently supplied complete O-deletion of the canonical restriction
to any original component union has a full terminal molecule-data
isomorphism to the restriction of the supplied global terminal molecule.
The target union is the actual `selectedComponentSet` of that global chain.

The construction compares the independent local chain with the actual
localized chain using proved line-coherent global confluence, then composes
with the localized chain's terminal isomorphism. The resulting line square
uses both original canonical restriction decoders and the actual global
line map. Forward and inverse terminal-line readers are proved explicitly.

No normal-form criterion, terminal-isomorphism existence, or dynamics
compatibility is assumed. Both complete chains are actual supplied or
constructed witnesses. This does not identify any prescribed flow,
collision oracle, or truncated-flow order factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction

noncomputable section

namespace AllODeletion

/-- Full terminal comparison for an arbitrary independently supplied local
complete deletion from the same canonical original restriction. The only
choice is a witness of the already proved line-coherent confluence theorem. -/
def restrictedNormalFormComparison
    {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (componentRestrictionData source deletion.source_wellFormed components)
      localTarget) :
    MoleculeDataIso localTarget
      (componentRestrictionData target deletion.target_wellFormed
        (deletion.selectedComponentSet components)) :=
  let constructed := deletion.componentRestrictionChain components
  let comparison := Classical.choice
    (allODeletionIsoNormalFormCriterion_proved
      (MoleculeDataIso.refl _) localDeletion constructed.localDeletion)
  comparison.targetIso.trans constructed.targetIso

/-- The comparison commutes with the actual supplied local deletion and
global deletion after decoding both canonical component restrictions. -/
theorem restrictedNormalFormComparison_line_source
    {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (componentRestrictionData source deletion.source_wellFormed components)
      localTarget)
    (line : (componentRestrictionData source deletion.source_wellFormed
      components).incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).lineEquiv.symm
      ((deletion.restrictedNormalFormComparison components localDeletion).incidenceIso.lineEquiv
        (localDeletion.lineEquiv line))).1 =
      deletion.lineEquiv
        ((canonicalComponentRestrictionRealization deletion.source_wellFormed
          components).lineEquiv.symm line).1 := by
  let constructed := deletion.componentRestrictionChain components
  let comparison := Classical.choice
    (allODeletionIsoNormalFormCriterion_proved
      (MoleculeDataIso.refl _) localDeletion constructed.localDeletion)
  change ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      (deletion.selectedComponentSet components)).lineEquiv.symm
    (constructed.targetIso.incidenceIso.lineEquiv
      (comparison.targetIso.incidenceIso.lineEquiv
        (localDeletion.lineEquiv line)))).1 = _
  rw [comparison.lineEquiv_map]
  exact constructed.line_source line

/-- Every line of the independently supplied local terminal has the exact
global ambient reader obtained by reversing that local deletion and then
following the actual global chain. This is not merely a cardinality map. -/
theorem restrictedNormalFormComparison_target_line_source
    {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (componentRestrictionData source deletion.source_wellFormed components)
      localTarget)
    (line : localTarget.incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).lineEquiv.symm
      ((deletion.restrictedNormalFormComparison components localDeletion).incidenceIso.lineEquiv
        line)).1 =
      deletion.lineEquiv
        ((canonicalComponentRestrictionRealization deletion.source_wellFormed
          components).lineEquiv.symm (localDeletion.lineEquiv.symm line)).1 := by
  simpa only [Equiv.apply_symm_apply] using
    deletion.restrictedNormalFormComparison_line_source components localDeletion
      (localDeletion.lineEquiv.symm line)

/-- Inverting the full terminal comparison and the supplied local deletion
recovers the exact original ambient source line of any selected global
terminal line. Both decoders and the original selected union are retained. -/
theorem restrictedNormalFormComparison_symm_line_source
    {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (componentRestrictionData source deletion.source_wellFormed components)
      localTarget)
    (line : (componentRestrictionData target deletion.target_wellFormed
      (deletion.selectedComponentSet components)).incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.source_wellFormed
        components).lineEquiv.symm
      (localDeletion.lineEquiv.symm
        ((deletion.restrictedNormalFormComparison components localDeletion).incidenceIso.lineEquiv.symm
          line))).1 =
      deletion.lineEquiv.symm
        ((canonicalComponentRestrictionRealization deletion.target_wellFormed
          (deletion.selectedComponentSet components)).lineEquiv.symm line).1 := by
  apply deletion.lineEquiv.injective
  rw [deletion.lineEquiv.apply_symm_apply]
  have hreader := deletion.restrictedNormalFormComparison_target_line_source
    components localDeletion
      ((deletion.restrictedNormalFormComparison components localDeletion).incidenceIso.lineEquiv.symm
        line)
  rw [Equiv.apply_symm_apply] at hreader
  exact hreader.symm

end AllODeletion

end

end Boltzmann.Molecule
