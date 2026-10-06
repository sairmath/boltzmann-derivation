module

public import Boltzmann.Molecule.Definition317ResidualActiveLines
public import Boltzmann.Molecule.AllODeletionCurrentLayerLines
public import Boltzmann.HardSphere.Section5ActualGeometricGateNormalForm

/-!
# Whole geometric residual pairs in original mixed current-layer coordinates

ONE original mixed-input conull set constructs ONE actual named admissible
C-reader. Every initial-past residual on that reader uses two particles
occurring in the original mixed current layer. The actual complete
O-deletion line map transports occurrence back, and its literal count chart
recovers the SAME original unordered physical pair. No selected support or
residual absence is a premise, and no candidate restriction is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualResidualCurrentLayer
open Classical Boltzmann.Molecule MeasureTheory
open Definition317GeometricGateNormalForm Definition317ResidualActiveLines
open scoped NNReal
noncomputable section

/-- ONE actual C-reader precedes all original current layers, queries and
pairs. Every residual pair is represented by two ORIGINAL mixed lines
occurring in that layer, with its physical names unchanged. -/
theorem ae_actualReduction_allO_residual_current_layer
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∃ (targetGamma : RawTrajectory d deleted.target.incidence.lineCount)
          (actual : AssociatedTopologicalReduction deleted.target epsilon targetGamma tau.1),
          targetGamma 0 = deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
          AdmissibleTrajectory epsilon targetGamma ∧
          actual.lineParticleEquiv = deleted.deletion.transportNormalizedLineLabeling labels ∧
          (∀ time ≤ associatedTransportTime data tau.1, ∀ particle,
            targetGamma time (finCongr deleted.deletion.lineCount_eq particle) = gamma time particle) ∧
          ∀ (layer : AtomLayer data.layers.bounds) (query : ℝ≥0),
            query ≤ associatedTransportTime data tau.1 →
            (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1) < query →
            query ≤ (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1) →
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              InitialPastResidual (deleted.deletion.transportNormalizedLineLabeling labels) actual query
                (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) →
              ∃ first second : data.incidence.Line,
                pair.1 = Sym2.mk (labels first) (labels second) ∧
                first ∈ data.layers.linesOccurringAt layer ∧ second ∈ data.layers.linesOccurringAt layer := by
  filter_upwards [Section5ActualGeometricGateNormalForm.ae_actualReduction_allO_gate_normal_form
    deleted labels hd positive tau lowest] with initial readers
  intro gamma r initialized named
  obtain ⟨targetGamma, actual, targetInitial, admissible, actualNamed, same, _normal⟩ :=
    readers gamma r initialized named
  refine ⟨targetGamma, actual, targetInitial, admissible, actualNamed, same, ?_⟩
  intro layer query bounded afterLower beforeUpper pair residual
  let targetLayer := AtomLayer.cast deleted.deletion.bounds_eq layer
  have targetBound := bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le
  have targetLower : (((targetLayer.1 - deleted.target.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1) < query := by
    simpa only [targetLayer, AtomLayer.val_cast, ← deleted.deletion.bounds_eq] using afterLower
  have targetUpper : query ≤ (((targetLayer.1 - deleted.target.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1) := by
    simpa only [targetLayer, AtomLayer.val_cast, ← deleted.deletion.bounds_eq] using beforeUpper
  obtain ⟨first, second, pairEq, firstOccurs, secondOccurs⟩ :=
    initialPastResidual_pair_occursAt admissible actual deleted.isCMolecule targetBound actualNamed
      targetLayer targetLower targetUpper _ residual
  obtain ⟨first, rfl⟩ := deleted.deletion.lineEquiv.surjective first
  obtain ⟨second, rfl⟩ := deleted.deletion.lineEquiv.surjective second
  refine ⟨first, second, ?_, ?_, ?_⟩
  · apply Sym2.map.injective (finCongr deleted.deletion.lineCount_eq).injective
    rw [Sym2.map_mk]
    change Sym2.map (finCongr deleted.deletion.lineCount_eq) pair.1 = _ at pairEq
    simpa only [deleted.deletion.transportNormalizedLineLabeling_apply] using pairEq
  · apply (data.layers.mem_linesOccurringAt layer first).mpr
    exact (deleted.deletion.lineOccursAt_lineEquiv_iff layer first).mp
      ((deleted.target.layers.mem_linesOccurringAt targetLayer _).mp firstOccurs)
  · apply (data.layers.mem_linesOccurringAt layer second).mpr
    exact (deleted.deletion.lineOccursAt_lineEquiv_iff layer second).mp
      ((deleted.target.layers.mem_linesOccurringAt targetLayer _).mp secondOccurs)

end
end Boltzmann.HardSphere.Section5ActualResidualCurrentLayer
