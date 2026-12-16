module

public import Boltzmann.HardSphere.Section5ActualDiscardedCarrier
public import Boltzmann.HardSphere.Section5ActualSubsetClassOperator

/-!
# Actual bounded rootless C existence on every literal subset

Pull the existing complete normalized C-class partition through the proved
subset chart, then apply the existing fixed rerooting. One ambient input
conull set supplies a genuine bounded full rootless C BODY witness on the
literal subset, including the empty subset. No new dynamics is constructed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original subset dynamics has an actual bounded full rootless
C-molecule witness on one ambient input conull set. -/
theorem ae_exists_actualSubset_rootlessC
    {d N ell Lambda Gamma : ℕ} (lambda : Definition51ParticleSubset N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∃ M : Definition53OneLayerCMolecule N ell,
        M.particleSet = lambda ∧ M.data.IsFull ∧ M.data.incidence.linkCount = 0 ∧
        (physicalOneLayerOfSubsetC M).molecule.labels.rootLabelSet M.data.layers = ∅ ∧
        (∀ component, physicalComponentBound (physicalOneLayerOfSubsetC M).molecule Lambda Gamma component) ∧
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial := by
  have projection := actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) lambda
  have inverse : MeasureTheory.QuasiMeasurePreserving
      (actualSubsetPhysicalChart (d := d) lambda).symm volume volume :=
    ((measurePreserving_definition51SubsetConfigurationEquiv d lambda).symm
      (definition51SubsetConfigurationMeasurableEquiv d lambda)).quasiMeasurePreserving.comp
        (measurePreserving_definition51FullConfigurationEquiv d (actualSubsetParticleCount lambda)).quasiMeasurePreserving
  have comparisons := (inverse.comp projection).ae
    (ae_actualSubsetClassMolecule_event (ell := ell) (Lambda := Lambda) (Gamma := Gamma) lambda hd positive)
  simp only [Function.comp_def, Equiv.symm_apply_apply] at comparisons
  filter_upwards [comparisons, projection.ae
    (ae_existsUnique_normalizedPhysicalCClass (N := actualSubsetParticleCount lambda)
      (ell := ell) (Gamma := Gamma) hd positive capPositive tau ellPositive)] with initial compare existsClass
  obtain ⟨cls, event, _⟩ := existsClass
  let original := actualSubsetClassMolecule lambda cls
  let M := rerootSubsetC original ∅
  refine ⟨M, rfl, cls.out.2.1, cls.out.1.1.linkCount_eq_zero, ?_, ?_, ?_⟩
  · exact definition57RerootLabeledMolecule_rootLabelSet_eq
      (physicalOneLayerOfSubsetC original).molecule ∅ (Finset.empty_subset _)
  · intro component
    exact cls.out.1.allComponentsBounded component
  · apply (actualTopologicalMoleculeEvent_rerootSubsetC_iff hd positive Lambda Gamma tau.1 original ∅ initial).mpr
    exact (compare cls initial rfl tau.1).mpr event

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
