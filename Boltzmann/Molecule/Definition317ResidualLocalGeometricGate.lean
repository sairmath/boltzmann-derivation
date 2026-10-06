module

public import Boltzmann.Molecule.Definition317CandidateLocalGeometricGate
public import Boltzmann.Molecule.Definition317RelativePrefixEarlyCoverage
public import Boltzmann.Molecule.Definition317GeometricGateNormalForm
public import Boltzmann.Molecule.Section5LayerCutActualPast

/-!
# An actual initial-past residual constructs the genuine local gate

Reuse the proved arbitrary-candidate coverage of every earlier layer.
An enabled omitted atom cannot lie earlier than the candidate's last
layer; its actual strict-past membership excludes every later layer.
The corrected positive-band uniqueness identifies that last layer with
the ORIGINAL query layer. Thus the residual atom is actually current.

The previously constructed arbitrary-candidate local relative geometry
then gives the literal local prefix and next-atom gate on the SAME
original physical pair. No local witness, current-atom premise, residual
exclusion or history alignment is assumed. This is the actual C-reader
case of the geometric residual; original mixed source-piece transport
and reverse gluing remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317GeometricGateNormalForm
open Classical Boltzmann.HardSphere
open MoleculeData.Section5LayerCutGoverning
open scoped NNReal
noncomputable section

/-- Every genuine whole initial-past residual on the included local pair
constructs a genuine local geometric witness and next-atom test. The
witness atom's current layer is derived from existing coverage and times. -/
theorem initialPastResidual_local_geometricNext
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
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
    (cutLabels : NormalizedLineLabeling
      (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer).incidence)
    (pair : DistinctParticlePair
      (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer).incidence.lineCount)
    (residual : InitialPastResidual labels whole query
      (particlePair ambient whole.moleculeWellFormed originalLayer cutLabels labels pair)) :
    let original := ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer
    let start : ℝ≥0 := ((originalLayer.1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let localGamma : RawTrajectory d original.incidence.lineCount := fun time particle =>
      gamma (time + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
    ∃ localCompleted,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1 cutLabels
        (restrictTrajectory localGamma (query - start)) localCompleted ∧
      MoleculePrescribedGate original cutLabels localCompleted pair := by
  obtain ⟨completed, geometric, atom, ready, atPair, _, past⟩ := residual
  rcases geometric with zero | ⟨candidate, ⟨relative⟩⟩
  · have positive : 0 < query := lt_of_le_of_lt zero_le afterLower
    exact ((ne_of_gt positive) zero.1).elim
  · have band : InPrescribedPositiveLayerBand
        (originalLayer.1 - ambient.layers.bounds.ellLo + 1) tau.1 query := by
      refine ⟨by omega, ?_, beforeUpper⟩
      simpa only [Nat.add_sub_cancel] using afterLower
    have indexEq := candidate.reduction.terminal_in_band.unique band
    let layer := candidate.data.layers.bounds.top
    have aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1 := indexEq
    have lower := Definition317RelativePrefixEarlyCoverage.enabled_localLayer_lower_bound
      admissible relative whole onlyC bounded domain atom ready
    have pastTime : whole.events.eventTime atom < query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using past
    have atomUpper : (ambient.layers.atomLayer atom).1 ≤ originalLayer.1 := by
      by_contra denied
      exact (not_lt_of_ge (query_le_eventTime_of_upper_layer ambient originalLayer whole query
        beforeUpper (by omega))) pastTime
    have current : ambient.layers.atomLayer atom = originalLayer := by
      apply Subtype.ext
      have atomLower := (ambient.layers.atomLayer atom).lower_le
      have originalLower := originalLayer.lower_le
      rw [indexEq] at lower
      omega
    have retained := (ambient.layers.mem_atomsAt originalLayer atom).mpr current
    have result := relative.candidateFinalLayerSource_geometricNext admissible layer originalLayer
      aligned rfl whole bounded domain cutLabels pair ⟨atom, retained⟩ ready atPair
    have startEq : ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1 =
        ((originalLayer.1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 := by
      rw [aligned, Nat.add_sub_cancel]
    let test (start : ℝ≥0) : Prop := ∃ localCompleted,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1 cutLabels
        (restrictTrajectory (fun time particle => gamma (time + start)
          (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm
            (cutLabels.symm particle)).1)) (query - start)) localCompleted ∧
      MoleculePrescribedGate
        (ambient.layerCutMoleculeData whole.moleculeWellFormed originalLayer)
        cutLabels localCompleted pair
    have tested : test (((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1) := result
    exact (congrArg test startEq).mp tested

end
end Boltzmann.Molecule.Definition317GeometricGateNormalForm
