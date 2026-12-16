module

public import Boltzmann.HardSphere.Section5RestrictedCComponentCharts
public import Boltzmann.HardSphere.Section5TopologicalActualRestriction
public import Boltzmann.Molecule.ComponentRestrictionTargetIso

/-!
# Original components are genuine restrictions of the selected C-base

Postcompose the existing canonical component restriction with the already
proved complete flattening isomorphism. This retains the original physical
labels and lets the existing actual restriction theorem compare paths.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (selected : Finset base.1.data.incidence.MoleculeComponent)

/-- The original component is the complete component restriction of the
selected base, represented in its original ambient data carrier. -/
def restrictedCOriginalComponentRestriction
    (component : (restrictedCBaseMolecule base selected).data.incidence.MoleculeComponent) :
    ComponentRestrictionRealization (restrictedCBaseMolecule base selected).data
      (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).data
      {component} :=
  (canonicalComponentRestrictionRealization (restrictedCBaseMolecule base selected).wellFormed {component}).mapTargetIso
    (restrictedCComponentDataIso base selected component)
    (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).wellFormed

private theorem originalLabel
    (component : (restrictedCBaseMolecule base selected).data.incidence.MoleculeComponent)
    (line : (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).data.incidence.Line) :
    (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).particleLabel
        ((restrictedCComponentDataIso base selected component).incidenceIso.lineEquiv line) =
      (restrictedCBaseMolecule base selected).particleLabel
        (((canonicalComponentRestrictionRealization (restrictedCBaseMolecule base selected).wellFormed
          {component}).lineEquiv.symm line).1) := by
  rw [restrictedCComponentDataIso_particleLabel]
  let innerLine := ((componentRestrictionLineNaming (restrictedCBaseMolecule base selected).data
    (restrictedCBaseMolecule base selected).wellFormed {component}).symm line).1
  have normalized : (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).particleLabel line =
      actualSubsetLabelEquiv (restrictedCBaseMolecule base selected).particleSet
        ((restrictedCBaseMolecule base selected).lineLabelEquiv innerLine) :=
    subsetNormalizedMolecule_particleLabel (restrictedCBaseMolecule base selected) innerLine
  rw [normalized, Equiv.symm_apply_apply]
  rfl

/-- Every target particle retains the literal original ambient label. -/
theorem restrictedCOriginalComponentRestriction_label
    (component : (restrictedCBaseMolecule base selected).data.incidence.MoleculeComponent)
    (line : (definition55CanonicalComponentMolecule base
      (restrictedCComponentEquiv base selected component).1).data.incidence.Line) :
    (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).particleLabel line =
      (restrictedCBaseMolecule base selected).particleLabel
        ((restrictedCOriginalComponentRestriction base selected component).lineEquiv.symm line).1 := by
  obtain ⟨localLine, rfl⟩ := (restrictedCComponentDataIso base selected component).incidenceIso.lineEquiv.surjective line
  change _ = (restrictedCBaseMolecule base selected).particleLabel
    (((canonicalComponentRestrictionRealization (restrictedCBaseMolecule base selected).wellFormed {component}).lineEquiv.symm
      ((restrictedCComponentDataIso base selected component).incidenceIso.lineEquiv.symm
        ((restrictedCComponentDataIso base selected component).incidenceIso.lineEquiv localLine))).1)
  rw [Equiv.symm_apply_apply]
  exact originalLabel base selected component localLine

/-- The corresponding original component uses only the selected particles. -/
theorem restrictedCOriginalComponent_particleSet_subset
    (component : (restrictedCBaseMolecule base selected).data.incidence.MoleculeComponent) :
    (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).particleSet ⊆
      (restrictedCBaseMolecule base selected).particleSet := by
  intro label member
  let target := definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1
  obtain ⟨line, same⟩ := target.lineLabelEquiv.surjective ⟨label, member⟩
  have labelEq := congrArg Subtype.val same
  change target.particleLabel line = label at labelEq
  rw [← labelEq, restrictedCOriginalComponentRestriction_label]
  exact (restrictedCBaseMolecule base selected).particleLabel_mem _

/-- On the actual selected BODY, every original component trajectory is
the restriction of the actual selected-subset trajectory for the entire
closed time interval. The existing dynamics theorem supplies the proof. -/
theorem ae_restrictedC_originalComponent_trajectory
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (tau : ℝ≥0), actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (restrictedCBaseMolecule base selected) initial →
      ∀ (component : (restrictedCBaseMolecule base selected).data.incidence.MoleculeComponent)
        (query : ℝ≥0), query ≤ tau →
      ∀ line : (definition55CanonicalComponentMolecule base
        (restrictedCComponentEquiv base selected component).1).data.incidence.Line,
        moleculePartialTrajectory hd positive Lambda Gamma
            (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1)
            initial query (Identity.equivFin line) =
          moleculePartialTrajectory hd positive Lambda Gamma (restrictedCBaseMolecule base selected)
            initial query (Identity.equivFin
              ((restrictedCOriginalComponentRestriction base selected component).lineEquiv.symm line).1) := by
  filter_upwards [ae_componentPartialTrajectory_eq_restriction hd positive Lambda Gamma] with initial comparison
  intro tau event component query bounded line
  exact comparison ell (restrictedCBaseMolecule base selected)
    (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1)
    {component} (restrictedCOriginalComponentRestriction base selected component)
    (restrictedCOriginalComponentRestriction_label base selected component)
    tau (Classical.choice event) query bounded line

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
