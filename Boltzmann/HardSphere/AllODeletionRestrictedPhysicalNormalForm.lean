module

public import Boltzmann.HardSphere.AllODeletionRestrictedNormalFormComparison
public import Boltzmann.Molecule.CanonicalComponentRestrictionFlatteningPhysical

/-!
# Physical labels on the exact restricted deletion comparison

Terminal labels are inherited from the original source through the actual
inverse deletion line map. They are not normalized again. Consequently
the full comparison of an independently chosen restricted deletion with
the selected global terminal restriction preserves every original physical
label, including non-root labels and labels of atom-free lines.

This constructs a physical labeled-molecule isomorphism from the proved
data isomorphism and its literal ambient line reader. It introduces no
label-coherence hypothesis and asserts no prescribed-flow compatibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction

noncomputable section

namespace AllODeletion

/-- The supplied terminal molecule with the literal original source labels
read through the inverse actual deletion line equivalence. -/
def physicalLabeledTarget (source : LabeledMolecule)
    {target : MoleculeData} (deletion : AllODeletion source.data target) :
    LabeledMolecule where
  data := target
  wellFormed := deletion.target_wellFormed
  labels := ⟨deletion.lineEquiv.symm.toEmbedding.trans source.labels.toEmbedding⟩

/-- Terminal physical labels retain the original particle identity. -/
@[simp] theorem physicalLabeledTarget_label (source : LabeledMolecule)
    {target : MoleculeData} (deletion : AllODeletion source.data target)
    (line : target.incidence.Line) :
    (physicalLabeledTarget source deletion).labels line =
      source.labels (deletion.lineEquiv.symm line) := rfl

/-- Along the actual forward deletion line map, the source label is unchanged. -/
theorem physicalLabeledTarget_label_map (source : LabeledMolecule)
    {target : MoleculeData} (deletion : AllODeletion source.data target)
    (line : source.data.incidence.Line) :
    (physicalLabeledTarget source deletion).labels (deletion.lineEquiv line) =
      source.labels line := by
  rw [physicalLabeledTarget_label, Equiv.symm_apply_apply]

/-- The independently chosen local terminal and the actual selected global
terminal restriction have a full physical-label-preserving isomorphism.
Both labelings inherit the ORIGINAL source labels, with no relabeling
assumption or replacement by an equal-sized carrier. -/
def restrictedPhysicalNormalFormComparison (source : LabeledMolecule)
    {target localTarget : MoleculeData}
    (deletion : AllODeletion source.data target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (canonicalComponentRestrictionLabeledMolecule source components).data localTarget) :
    PhysicalLabeledMoleculeIso
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      (canonicalComponentRestrictionLabeledMolecule
        (physicalLabeledTarget source deletion) (deletion.selectedComponentSet components)) where
  dataIso := deletion.restrictedNormalFormComparison components localDeletion
  label_map line := by
    change source.labels (deletion.lineEquiv.symm
      ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).lineEquiv.symm
        ((deletion.restrictedNormalFormComparison components localDeletion
          ).incidenceIso.lineEquiv line)).1) =
      source.labels ((canonicalComponentRestrictionRealization source.wellFormed
        components).lineEquiv.symm (localDeletion.lineEquiv.symm line)).1
    rw [deletion.restrictedNormalFormComparison_target_line_source,
      Equiv.symm_apply_apply]

end AllODeletion

end

end Boltzmann.Molecule
