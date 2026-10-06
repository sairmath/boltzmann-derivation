module

public import Boltzmann.HardSphere.AllODeletionRestrictedPhysicalNormalForm
public import Boltzmann.Molecule.ComponentRestrictionNaturality
public import Boltzmann.Molecule.CanonicalComponentRestrictionFlatteningPhysical

/-!
# Exact physical comparison of restricted terminal components

An arbitrary complete-component union of an independently supplied local
deletion terminal is mapped through the proved physical normal-form
comparison. The resulting nested restriction of the actual global terminal
is flattened by its literal original-component decoder.

The target component finset is exactly this mapped-and-flattened image.
The full molecule-data isomorphism preserves every inherited physical
label, and its ambient terminal-line reader is the original outer comparison
applied after the actual local inner decoder. Empty selections and atom-free
lines require no additional hypotheses.

This does not identify the target finset with a separately chosen original
cluster, and asserts no prescribed-flow or truncated-order compatibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction

noncomputable section

namespace AllODeletion

variable (source : LabeledMolecule) {target localTarget : MoleculeData}
    (deletion : AllODeletion source.data target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (canonicalComponentRestrictionLabeledMolecule source components).data localTarget)
    (inner : Finset localTarget.incidence.MoleculeComponent)

/-- The exact global terminal component image: first map through the actual
physical normal-form comparison, then decode the outer restriction. -/
def restrictedTerminalComponentSet : Finset target.incidence.MoleculeComponent :=
  canonicalComponentRestrictionFlatteningComponents deletion.target_wellFormed
    (deletion.selectedComponentSet components)
    (inner.map (restrictedPhysicalNormalFormComparison source deletion components
      localDeletion).exactComponentEquiv.toEmbedding)

/-- Literal mapped-and-flattened component formula, without cardinality
replacement or an independently supplied target selection. -/
theorem restrictedTerminalComponentSet_eq :
    restrictedTerminalComponentSet source deletion components localDeletion inner =
      canonicalComponentRestrictionFlatteningComponents deletion.target_wellFormed
        (deletion.selectedComponentSet components)
        (inner.map (restrictedPhysicalNormalFormComparison source deletion components
          localDeletion).exactComponentEquiv.toEmbedding) := rfl

/-- Restrict the genuine physical normal-form comparison and flatten the
actual nested target restriction. All five carriers, complete layer data,
internal initial-link pairs, and every physical line label are preserved. -/
def restrictedTerminalComponentPhysicalIso :
    PhysicalLabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule
        (physicalLabeledTarget
          (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
        inner)
      (canonicalComponentRestrictionLabeledMolecule
        (physicalLabeledTarget source deletion)
        (restrictedTerminalComponentSet source deletion components localDeletion inner)) :=
  let outerIso := restrictedPhysicalNormalFormComparison source deletion components
    localDeletion
  (outerIso.canonicalComponentRestrictionPhysicalIso inner).trans
    (canonicalComponentRestrictionFlatteningPhysicalIso
      (physicalLabeledTarget source deletion) (deletion.selectedComponentSet components)
      (inner.map outerIso.exactComponentEquiv.toEmbedding))

/-- Decode the composite comparison into the ACTUAL global terminal. The
result is exactly the outer normal-form line map after the local terminal
inner decoder. Injectivity of inherited physical labels reflects this
identity; no label-coherence hypothesis is introduced. -/
theorem restrictedTerminalComponentPhysicalIso_line_target
    (line : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      inner).data.incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (restrictedTerminalComponentSet source deletion components localDeletion inner)
      ).lineEquiv.symm
      ((restrictedTerminalComponentPhysicalIso source deletion components localDeletion inner
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      ((canonicalComponentRestrictionRealization deletion.target_wellFormed
          (deletion.selectedComponentSet components)).lineEquiv.symm
        ((restrictedPhysicalNormalFormComparison source deletion components localDeletion
          ).dataIso.incidenceIso.lineEquiv
          ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed inner
            ).lineEquiv.symm line).1)).1 := by
  apply (physicalLabeledTarget source deletion).labels.injective
  exact ((restrictedTerminalComponentPhysicalIso source deletion components localDeletion inner
    ).label_map line).trans
    ((restrictedPhysicalNormalFormComparison source deletion components localDeletion
      ).label_map
      ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed inner
        ).lineEquiv.symm line).1).symm

/-- The same ambient terminal line is read directly through the original
local inverse deletion, the original source restriction, and the supplied
global forward deletion. This retains the literal original source line. -/
theorem restrictedTerminalComponentPhysicalIso_line_source
    (line : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      inner).data.incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (restrictedTerminalComponentSet source deletion components localDeletion inner)
      ).lineEquiv.symm
      ((restrictedTerminalComponentPhysicalIso source deletion components localDeletion inner
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      deletion.lineEquiv
        ((canonicalComponentRestrictionRealization source.wellFormed components).lineEquiv.symm
          (localDeletion.lineEquiv.symm
            ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed inner
              ).lineEquiv.symm line).1)).1 := by
  rw [restrictedTerminalComponentPhysicalIso_line_target]
  exact deletion.restrictedNormalFormComparison_target_line_source components localDeletion
    ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed inner
      ).lineEquiv.symm line).1

end AllODeletion

end

end Boltzmann.Molecule
