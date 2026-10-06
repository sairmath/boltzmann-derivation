module

public import Boltzmann.HardSphere.Section5DiscardedCanonicalBase
public import Boltzmann.HardSphere.Section5ActualMoleculeChartComparison

/-!
# Original C components in the exact restricted physical chart

The old complete canonical-restriction flattening supplies the component
isomorphisms. The subset normalization changes only physical coordinates;
the original component decoder and all of its particle labels remain.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (selected : Finset base.1.data.incidence.MoleculeComponent)

/-- The original selected C-base on its literal inherited ambient labels. -/
def restrictedCBaseMolecule : Definition53OneLayerCMolecule N ell where
  data := componentRestrictionData base.1.data base.1.wellFormed selected
  wellFormed := canonicalRestrictionWellFormed base.1.wellFormed selected
  isCMolecule := (canonicalComponentRestrictionRealization base.1.wellFormed selected).target_isCMolecule base.1.isCMolecule
  layer_positive := base.1.layer_positive
  lowestLayer_eq := base.1.lowestLayer_eq
  highestLayer_eq := base.1.highestLayer_eq
  particleSet := definition510Equation517LabeledMoleculeParticleSubset N
    (canonicalComponentRestrictionLabeledMolecule (definition510BaseLabeledMolecule base) selected)
  lineLabelEquiv := definition510Equation517LabeledMoleculeLineLabelEquiv
    (canonicalComponentRestrictionLabeledMolecule (definition510BaseLabeledMolecule base) selected) (by
      intro label member
      obtain ⟨line, rfl⟩ := ((canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected).labels.mem_labelSet label).mp member
      exact (base.1.particleLabel
        ((componentRestrictionLineNaming base.1.data base.1.wellFormed selected).symm line).1).2)

/-- The selected C-base in the exact subset chart of the actual (5.6). -/
abbrev restrictedNormalizedCBase := subsetNormalizedMolecule (restrictedCBaseMolecule base selected)

/-- Exact local connected components correspond to the selected original
connected components; there is no additional component multiplicity. -/
def restrictedCComponentEquiv :
    (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent ≃
      {component // component ∈ selected} :=
  (canonicalComponentRestrictionRealization base.1.wellFormed selected).moleculeComponentEquivSelectedSource

private theorem flattened_singleton
    (component : (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent) :
    canonicalComponentRestrictionFlatteningComponents base.1.wellFormed selected {component} =
      {(restrictedCComponentEquiv base selected component).1} := rfl

private def componentPhysicalIso
    (component : (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent) :
    PhysicalLabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule
        (canonicalComponentRestrictionLabeledMolecule (definition510BaseLabeledMolecule base) selected) {component})
      (canonicalComponentRestrictionLabeledMolecule (definition510BaseLabeledMolecule base)
        {(restrictedCComponentEquiv base selected component).1}) := by
  have iso := canonicalComponentRestrictionFlatteningPhysicalIso
    (definition510BaseLabeledMolecule base) selected {component}
  erw [flattened_singleton base selected component] at iso
  exact iso

/-- The COMPLETE original component-data isomorphism, reusing the existing
flattening theorem on all five carriers and all layer fields. -/
def restrictedCComponentDataIso
    (component : (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent) :
    MoleculeDataIso
      (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).data
      (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).data :=
  (componentPhysicalIso base selected component).dataIso

/-- The component isomorphism reads exactly the original physical label
after undoing the subset chart, including each atom-free particle line. -/
theorem restrictedCComponentDataIso_particleLabel
    (component : (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent)
    (line : (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).data.incidence.Line) :
    (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).particleLabel
        ((restrictedCComponentDataIso base selected component).incidenceIso.lineEquiv line) =
      ((actualSubsetLabelEquiv (restrictedCBaseMolecule base selected).particleSet).symm
        ((definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).particleLabel line)).1 := by
  have labels := (componentPhysicalIso base selected component).label_map line
  let innerLine := ((componentRestrictionLineNaming (restrictedCBaseMolecule base selected).data
    (restrictedCBaseMolecule base selected).wellFormed {component}).symm line).1
  have normalized : (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).particleLabel line =
      actualSubsetLabelEquiv (restrictedCBaseMolecule base selected).particleSet
        ((restrictedCBaseMolecule base selected).lineLabelEquiv innerLine) :=
    subsetNormalizedMolecule_particleLabel (restrictedCBaseMolecule base selected) innerLine
  rw [normalized, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact labels

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
