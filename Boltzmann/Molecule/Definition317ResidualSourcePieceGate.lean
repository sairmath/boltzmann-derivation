module

public import Boltzmann.Molecule.Definition317ResidualLocalGeometricGate
public import Boltzmann.Molecule.Definition317GeometricPrescriptionNaturality

/-!
# An actual whole residual gives a source-piece geometric next test

Reuse the completed arbitrary-candidate local relative construction and
the full molecule-data naturality theorem. The resulting original-piece
prefix is the actual reindexed CLOSED local history, with its original
partial terminal and unordered physical pair. Canonical charts provide
the compatibility proof internally. The input cut/piece isomorphism must
be a complete data isomorphism; the constructed Figure-11 comparison is
its intended source. This is not selected-dynamics identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317GeometricGateNormalForm
open Classical Boltzmann.HardSphere
open MoleculeData.Section5LayerCutGoverning
open scoped NNReal
noncomputable section

/-- A real initial-past residual constructs the original-piece geometric
prefix and next gate on the exact mapped closed local history. No local
relative witness, target prefix, target next gate or chart compatibility
is supplied. A complete cut/piece data isomorphism remains explicit. -/
theorem initialPastResidual_sourcePiece_geometricNext
    {d : ℕ} {ambient piece : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (originalLayer : AtomLayer ambient.layers.bounds) (query : ℝ≥0)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (afterLower : ((originalLayer.1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 < query)
    (beforeUpper : query ≤ ((originalLayer.1 - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1)
    (iso : MoleculeDataIso (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer) piece)
    (pair : DistinctParticlePair
      (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer).incidence.lineCount)
    (residual : InitialPastResidual labels whole query
      (particlePair ambient whole.moleculeWellFormed originalLayer
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer)) labels pair)) :
    let original := ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer
    let cutLabels := MoleculeDataIso.canonicalNormalizedLineLabeling original
    let start : ℝ≥0 := ((originalLayer.1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let localGamma : RawTrajectory d original.incidence.lineCount := fun time particle =>
      gamma (time + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
    ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1
        (MoleculeDataIso.canonicalNormalizedLineLabeling piece)
        (finiteLabelHistoryEquiv iso.lineFinEquiv (query - start)
          (restrictTrajectory localGamma (query - start))) completed ∧
      MoleculePrescribedGate piece (MoleculeDataIso.canonicalNormalizedLineLabeling piece)
        completed (distinctLabelPairCongr iso.lineFinEquiv pair) := by
  let cutLabels := MoleculeDataIso.canonicalNormalizedLineLabeling
    (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer)
  obtain ⟨completed, geometric, gate⟩ := initialPastResidual_local_geometricNext admissible whole onlyC
    domain originalLayer query bounded afterLower beforeUpper cutLabels pair residual
  refine ⟨completed.map iso.incidenceIso.atomEquiv.toEmbedding, ?_, ?_⟩
  · exact (iso.definition317GeometricPrefix_map_iff tau.1 cutLabels
      (MoleculeDataIso.canonicalNormalizedLineLabeling piece)
      iso.normalizedLineLabelingCompatible_canonical _ completed).mpr geometric
  · exact (iso.moleculePrescribedGate_map_iff cutLabels
      (MoleculeDataIso.canonicalNormalizedLineLabeling piece)
      iso.normalizedLineLabelingCompatible_canonical completed pair).mpr gate

end
end Boltzmann.Molecule.Definition317GeometricGateNormalForm
