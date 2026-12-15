module

public import Boltzmann.HardSphere.Section5RestrictedCComponentCharts
public import Boltzmann.HardSphere.Section5ActualPairChartComparison

/-!
# Actual original component events after restricting the C-base

Pull the already proved selected-input comparisons through physical
restriction. The exact component flattening supplies all line phases.
One local full-input set precedes every original ambient input with the
same selected coordinates and all original component events.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d K N ell : ℕ}

/-- Literal coordinate restriction pulls back every local volume-null set. -/
theorem actualSubsetRestriction_quasiMeasurePreserving (lambda : Definition51ParticleSubset N) :
    MeasureTheory.QuasiMeasurePreserving (definition51RestrictConfiguration (d := d) lambda) volume volume := by
  have inverse : MeasureTheory.QuasiMeasurePreserving (actualSubsetPhysicalChart (d := d) lambda).symm volume volume :=
    ((measurePreserving_definition51SubsetConfigurationEquiv d lambda).symm
      (definition51SubsetConfigurationMeasurableEquiv d lambda)).quasiMeasurePreserving.comp
        (measurePreserving_definition51FullConfigurationEquiv d (actualSubsetParticleCount lambda)).quasiMeasurePreserving
  convert inverse.comp (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) lambda) using 1
  funext initial
  exact ((actualSubsetPhysicalChart lambda).symm_apply_apply _).symm

/-- The actual BODY comparison on one first FULL input set before every
matching second ambient input; no condition on its other coordinates. -/
theorem ae_moleculeDataIso_event_fullInputs
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    {first : Definition53OneLayerCMolecule K ell} {second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data) :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput (second.particleLabel (iso.incidenceIso.lineEquiv line)) =
        firstInput (first.particleLabel line)) → ∀ tau : ℝ≥0,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau first firstInput ↔
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau second secondInput := by
  filter_upwards [(actualSubsetRestriction_quasiMeasurePreserving (d := d) first.particleSet).ae
    (ae_moleculeDataIso_event_allInputs hd positive Lambda Gamma iso)] with firstInput comparison
  exact fun secondInput => comparison firstInput secondInput rfl

/-- The original pair-union no-cross comparison in full input coordinates,
again before any matching ambient input or closed window is selected. -/
theorem ae_pairDataIso_noCross_fullInputs
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    {source : Definition53DisjointMoleculePair K ell} {target : Definition53DisjointMoleculePair N ell}
    (firstIso : MoleculeDataIso source.first.data target.first.data)
    (secondIso : MoleculeDataIso source.second.data target.second.data) :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput (target.first.particleLabel (firstIso.incidenceIso.lineEquiv line)) =
        firstInput (source.first.particleLabel line)) →
      (∀ line, secondInput (target.second.particleLabel (secondIso.incidenceIso.lineEquiv line)) =
        firstInput (source.second.particleLabel line)) → ∀ tau : ℝ≥0,
      NoCrossCollision hd positive Lambda Gamma tau source firstInput ↔
        NoCrossCollision hd positive Lambda Gamma tau target secondInput := by
  filter_upwards [(actualSubsetRestriction_quasiMeasurePreserving (d := d) source.unionParticleSet).ae
    (ae_pairDataIso_noCross_allInputs firstIso secondIso hd positive Lambda Gamma)] with firstInput comparison
  exact fun secondInput => comparison firstInput secondInput rfl

variable (base : Definition55FullOneLayerCMolecule N ell)
  (selected : Finset base.1.data.incidence.MoleculeComponent)

/-- The component chart reads exactly the initial phases of the original
selected component. All complementary ambient phases remain arbitrary. -/
theorem restrictedCComponent_phases
    (localInput : Definition51FullConfiguration d
      (actualSubsetParticleCount (restrictedCBaseMolecule base selected).particleSet))
    (originalInput : Definition51FullConfiguration d N)
    (inputs : actualSubsetPhysicalChart (restrictedCBaseMolecule base selected).particleSet
      (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput) = localInput)
    (component : (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent)
    (line : (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).data.incidence.Line) :
    originalInput ((definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1).particleLabel
      ((restrictedCComponentDataIso base selected component).incidenceIso.lineEquiv line)) =
      localInput ((definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).particleLabel line) := by
  rw [restrictedCComponentDataIso_particleLabel]
  have read := actualSubsetPhysicalChart_apply (restrictedCBaseMolecule base selected).particleSet
    (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput)
    ((actualSubsetLabelEquiv (restrictedCBaseMolecule base selected).particleSet).symm
      ((definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component).particleLabel line))
  rw [Equiv.apply_symm_apply, inputs] at read
  exact read.symm

/-- ALL original selected component BODY events agree with the actual
normalized local component events on ONE local full-input conull set. -/
theorem ae_restrictedCComponent_events
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ localInput : Definition51FullConfiguration d
      (actualSubsetParticleCount (restrictedCBaseMolecule base selected).particleSet) ∂volume,
      ∀ originalInput : Definition51FullConfiguration d N,
      actualSubsetPhysicalChart (restrictedCBaseMolecule base selected).particleSet
        (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput) = localInput →
      ∀ (component : (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent) (tau : ℝ≥0),
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
          (definition55CanonicalComponentMolecule (restrictedNormalizedCBase base selected) component) localInput ↔
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
          (definition55CanonicalComponentMolecule base (restrictedCComponentEquiv base selected component).1) originalInput := by
  letI : Fintype (restrictedNormalizedCBase base selected).1.data.incidence.MoleculeComponent := Fintype.ofFinite _
  have allComponents := ae_all_iff.mpr (fun component => ae_moleculeDataIso_event_fullInputs hd positive Lambda Gamma
    (restrictedCComponentDataIso base selected component))
  filter_upwards [allComponents] with localInput comparisons
  intro originalInput inputs component tau
  exact comparisons component originalInput (restrictedCComponent_phases base selected localInput originalInput inputs component) tau

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
