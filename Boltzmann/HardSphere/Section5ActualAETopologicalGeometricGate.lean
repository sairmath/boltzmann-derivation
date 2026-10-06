module

public import Boltzmann.HardSphere.Section5ActualAETopologicalCaps
public import Boltzmann.Molecule.Definition317GeometricPrefixTruncatedGate

/-!
# The actual body event consumes the original geometric gate

ONE full physical input conull set precedes every subset, molecule, width,
query and geometric relative prefix. The native actual T certificate and
its chart are constructed from the subset representative. Original component
caps and the geometric collision embedding then force an accepted physical
precollision to be a real collision. No ungated Footnote 7 clause is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The body event supplies the reverse geometric collision law on the SAME
actual subset trajectory. All geometric prefix choices remain after the
single full-input AE quantifier; the complete atom set is never identified
with the arbitrary relative-prefix witness. -/
theorem ae_allTopologicalMolecules_collision_of_geometricPrefix
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (M : Definition53OneLayerCMolecule N ell) (tau query : ℝ≥0),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial →
        ∀ (completed : AtomSubmolecule M.data),
          Definition317GeometricPrefix (epsilon := epsilon) tau Identity.equivFin
            (restrictTrajectory (moleculePartialTrajectory hd positive Lambda Gamma M initial) query)
            completed →
          ∀ pair : DistinctParticlePair M.data.incidence.lineCount,
            MoleculePrescribedGate M.data Identity.equivFin completed pair →
            ParticlePairPrecollisionalAt epsilon
              (moleculePartialTrajectory hd positive Lambda Gamma M initial) query pair →
            ParticlePairCollisionAt epsilon
              (moleculePartialTrajectory hd positive Lambda Gamma M initial) query pair := by
  filter_upwards [ae_allSubsetInitials_good (N := N) positive] with initial good
  intro ell M tau query event completed geometry pair gate precollision
  obtain ⟨witness⟩ := event
  let input := definition51SubsetConfigurationEquiv d M.particleSet
    (definition51RestrictConfiguration M.particleSet initial)
  let realization := alexanderTruncatedHistoryRegularRealization
    (N := Fintype.card (Definition51SubsetLabel M.particleSet)) hd positive Lambda Gamma
  let certificate := realization.certificate input (good.2 M.particleSet)
  have chosen : certificate.trajectory = subsetRawTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet initial) := by
    unfold subsetRawTrajectory subsetRealization
    rw [section4Causal_trajectory_eq_alexanderTruncated]
    exact (realization.extendTrajectory_eq_certificate (fun point _ => point) (good.2 M.particleSet)).symm
  have same : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma M initial)
      certificate.trajectory M.lineToSubsetIndexEquiv := by
    intro time particle
    change subsetRawTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet initial) time
      (M.lineToSubsetIndexEquiv particle) = certificate.trajectory time (M.lineToSubsetIndexEquiv particle)
    rw [chosen]
  have caps := topologicalReduction_componentCaps_of_truncated certificate capPositive
    witness.reduction M.isCMolecule same
  have regular := same.symm.section5_regularTrajectoryOn_map
    (certificate.regularTrajectoryOn_of_notMem_exceptional (good.2 M.particleSet) query)
  exact Definition317GeometricPrefixTruncatedGate.collision_of_geometricPrefix_of_conjugate
    M.wellFormed Identity.equivFin caps certificate same regular geometry pair gate precollision

end
end Boltzmann.HardSphere.Section5ActualAE
