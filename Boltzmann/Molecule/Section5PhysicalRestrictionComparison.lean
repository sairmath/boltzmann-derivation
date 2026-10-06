module

public import Boltzmann.Molecule.Section5ComponentRestrictionComparison
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalReconstructionEdgeNaturality

/-!
# Exact comparison of physical complete-component presentations

Source: equations (5.26)--(5.29), arXiv:2408.07818v3, pp. 46--47.
This transports independently supplied COMPLETE component realizations
through an actual physical ambient isomorphism. The canonical restriction
is only an intermediate object. Both the line and raw-edge reader are
proved; equality of labels is not used to infer equality of edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PhysicalLabeledMoleculeIso
open ComponentRestrictionConstruction Boltzmann.HardSphere
noncomputable section

variable {source target : LabeledMolecule} {firstTarget secondTarget : MoleculeData}

/-- Compare actual restrictions via their already proved canonical
realizations and the exact ambient restriction naturality. -/
def section5RealizationDataIso
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceComponents : Finset source.data.incidence.MoleculeComponent)
    (targetComponents : Finset target.data.incidence.MoleculeComponent)
    (mapped : sourceComponents.map iso.exactComponentEquiv.toEmbedding = targetComponents)
    (first : ComponentRestrictionRealization source.data firstTarget sourceComponents)
    (second : ComponentRestrictionRealization target.data secondTarget targetComponents) :
    MoleculeDataIso firstTarget secondTarget :=
  (first.section5ComparisonDataIso
    (canonicalComponentRestrictionRealization source.wellFormed sourceComponents)).trans
      ((moleculeDataIsoCastTarget
        (congrArg (componentRestrictionData target.data target.wellFormed) mapped)
        (iso.componentRestrictionDataIso sourceComponents)).trans
          ((canonicalComponentRestrictionRealization target.wellFormed targetComponents
            ).section5ComparisonDataIso second))

/-- The independently realized target edge has exactly the transported
ambient owner, including its serial position on the line. -/
theorem section5RealizationDataIso_edgeReader
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceComponents : Finset source.data.incidence.MoleculeComponent)
    (targetComponents : Finset target.data.incidence.MoleculeComponent)
    (mapped : sourceComponents.map iso.exactComponentEquiv.toEmbedding = targetComponents)
    (first : ComponentRestrictionRealization source.data firstTarget sourceComponents)
    (second : ComponentRestrictionRealization target.data secondTarget targetComponents)
    (edge : firstTarget.incidence.Edge) :
    (second.edgeEquiv.symm
      ((iso.section5RealizationDataIso sourceComponents targetComponents mapped first second
        ).incidenceIso.edgeEquiv edge)).1 =
      iso.dataIso.incidenceIso.edgeEquiv (first.edgeEquiv.symm edge).1 := by
  change (second.edgeEquiv.symm (second.edgeEquiv
    ((componentRestrictionEdgeNaming target.data targetComponents).symm
      ((moleculeDataIsoCastTarget
        (congrArg (componentRestrictionData target.data target.wellFormed) mapped)
        (iso.componentRestrictionDataIso sourceComponents)).incidenceIso.edgeEquiv
          (componentRestrictionEdgeNaming source.data sourceComponents
            (first.edgeEquiv.symm edge)))))).1 = _
  rw [Equiv.symm_apply_apply]
  simpa only [Equiv.symm_apply_apply] using
    Boltzmann.HardSphere.componentRestrictionDataIsoCastTarget_edgeNaming iso
      sourceComponents targetComponents mapped
        (componentRestrictionEdgeNaming source.data sourceComponents (first.edgeEquiv.symm edge))

/-- The physical owner of every independently realized line is transported
by the SAME comparison which transports the raw edges. -/
theorem section5RealizationDataIso_lineReader
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceComponents : Finset source.data.incidence.MoleculeComponent)
    (targetComponents : Finset target.data.incidence.MoleculeComponent)
    (mapped : sourceComponents.map iso.exactComponentEquiv.toEmbedding = targetComponents)
    (first : ComponentRestrictionRealization source.data firstTarget sourceComponents)
    (second : ComponentRestrictionRealization target.data secondTarget targetComponents)
    (line : firstTarget.incidence.Line) :
    (second.lineEquiv.symm
      ((iso.section5RealizationDataIso sourceComponents targetComponents mapped first second
        ).incidenceIso.lineEquiv line)).1 =
      iso.dataIso.incidenceIso.lineEquiv (first.lineEquiv.symm line).1 := by
  change (second.lineEquiv.symm (second.lineEquiv
    ((componentRestrictionLineNaming target.data target.wellFormed targetComponents).symm
      ((moleculeDataIsoCastTarget
        (congrArg (componentRestrictionData target.data target.wellFormed) mapped)
        (iso.componentRestrictionDataIso sourceComponents)).incidenceIso.lineEquiv
          (componentRestrictionLineNaming source.data source.wellFormed sourceComponents
            (first.lineEquiv.symm line)))))).1 = _
  rw [Equiv.symm_apply_apply]
  simpa only [Equiv.symm_apply_apply] using
    Boltzmann.HardSphere.componentRestrictionDataIsoCastTarget_lineNaming iso
      sourceComponents targetComponents mapped
        (componentRestrictionLineNaming source.data source.wellFormed sourceComponents
          (first.lineEquiv.symm line))

end
end Boltzmann.Molecule.PhysicalLabeledMoleculeIso
