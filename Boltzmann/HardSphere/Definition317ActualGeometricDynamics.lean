module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.HardSphere.AlexanderWellDefinedness
public import Boltzmann.HardSphere.AdmissibleHistoryReindex
public import Boltzmann.Molecule.Definition73AllODeletionLiteralCoordinates

/-!
# Constructed dynamics for the geometric Definition-3.17 property

The existing Alexander theorem is applied to the actual geometric
history property, after a genuine complete O-deletion and its original
particle-count transport. It constructs certificates on its physical
initial conull set. The same set works before ALL positive widths and
ALL query times, including zero. Exceptional inputs retain the existing
stationary raw fallback, without a certificate claim there.

The collision iff below contains the actual geometric prefix and original
next-atom predicate, not an arbitrary IsPrescribed certificate. Fullness,
lowest-layer-one and time-blind-replay acceptance are not hypotheses.
The local atom layers are read by the geometric relative certificate.
No equality with the old replay is claimed or needed for this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition317ActualGeometricDynamics

open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- The last paragraph of Definition 3.17, with the actual completed
O-deletion and the original equal-count particle chart. -/
def allOGeometricGoverning
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) :
    ModifiedGoverningProperty d data.incidence.lineCount epsilon :=
  reindexGoverningPropertyParticleCount deleted.deletion.lineCount_eq
    (definition317GeometricGoverning tau.1
      (deleted.deletion.transportNormalizedLineLabeling labels))

private theorem reindex_property_apply
    {d N K : ℕ} {epsilon : ℝ} (same : N = K)
    (property : ModifiedGoverningProperty d K epsilon)
    (query : ℝ≥0) (history : AdmissibleHistory d N epsilon query)
    (pair : DistinctParticlePair N) :
    reindexGoverningPropertyParticleCount same property query history pair =
      property query (admissibleHistoryEquiv (finCongr same) epsilon query history)
        (distinctLabelPairCongr (finCongr same) pair) := by
  cases same
  congr 1
  apply Subtype.ext
  change pair.1 = Sym2.map id pair.1
  exact (congrFun Sym2.map_id pair.1).symm

/-- The actual original-coordinate governing decision is exactly the
geometric candidate/submolecule/next-atom test in the genuine deleted
C-molecule. The equality cast changes neither time nor physical labels. -/
theorem allOGeometricGoverning_eq_true_iff
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth)
    (query : ℝ≥0)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    allOGeometricGoverning deleted labels tau query history pair = true ↔
      ∃ completed,
        Definition317GeometricPrefix (epsilon := epsilon) tau.1
          (deleted.deletion.transportNormalizedLineLabeling labels)
          (finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query history.1)
          completed ∧
        MoleculePrescribedGate deleted.target
          (deleted.deletion.transportNormalizedLineLabeling labels) completed
          (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) := by
  rw [allOGeometricGoverning, reindex_property_apply,
    definition317GeometricGoverning_eq_true_iff]
  rfl

/-- The proved Alexander construction supplies the actual geometric
prescription. No dynamics or semantic-certificate premise is supplied. -/
def geometricRealization
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ModifiedDynamicsRegularRealization (d := d) epsilon (allOGeometricGoverning deleted labels tau) :=
  alexanderModifiedDynamicsRegularRealization hd positive
    (allOGeometricGoverning deleted labels tau)

/-- Original physical-coordinate trajectory, with the existing raw
stationary fallback only on the Alexander exceptional set. -/
def geometricTrajectory
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Configuration d data.incidence.lineCount) :
    RawTrajectory d data.incidence.lineCount :=
  (geometricRealization deleted labels hd positive tau).trajectory initial

/-- The original initial phase is retained pointwise, including on the
raw exceptional fallback. -/
theorem geometricTrajectory_zero
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Configuration d data.incidence.lineCount) :
    geometricTrajectory deleted labels hd positive tau initial 0 = initial :=
  (geometricRealization deleted labels hd positive tau).trajectory_zero initial

private theorem alexander_reindex_trajectory
    {d N K : ℕ} {epsilon : ℝ} (same : N = K)
    (property : ModifiedGoverningProperty d K epsilon)
    (hd : 2 ≤ d) (positive : 0 < epsilon)
    (initial : Configuration d N) (query : ℝ≥0) (particle : Fin N) :
    (alexanderModifiedDynamicsRegularRealization hd positive
      (reindexGoverningPropertyParticleCount same property)).trajectory initial query particle =
      (alexanderModifiedDynamicsRegularRealization hd positive property).trajectory
        (fun target => initial ((finCongr same).symm target)) query (finCongr same particle) := by
  cases same
  rfl

/-- Exact original-coordinate readback of the SAME constructed deleted
flow. The actual AllO physical chart and original particle reader are
used, including on raw exceptional inputs. -/
theorem geometricTrajectory_deleted_readback
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Configuration d data.incidence.lineCount)
    (query : ℝ≥0) (particle : Fin data.incidence.lineCount) :
    geometricTrajectory deleted labels hd positive tau initial query particle =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (definition317GeometricGoverning tau.1
          (deleted.deletion.transportNormalizedLineLabeling labels))).trajectory
        (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
        query (finCongr deleted.deletion.lineCount_eq particle) := by
  exact alexander_reindex_trajectory deleted.deletion.lineCount_eq _ hd positive initial query particle

/-- ONE original initial-volume conull set precedes EVERY width and
query. The real certificate supplies regularity and the exact original
NONSTRICT precollision iff with the geometric history test. -/
theorem ae_geometricTrajectory_collision_iff
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ tau : PositiveLayerWidth,
        let gamma := geometricTrajectory deleted labels hd positive tau initial
        AdmissibleTrajectory epsilon gamma ∧
          (∀ query : ℝ≥0, RegularTrajectoryOn epsilon gamma query) ∧
          ∀ (query : ℝ≥0) (pair : DistinctParticlePair data.incidence.lineCount),
            ParticlePairCollisionAt epsilon gamma query pair ↔
              ParticlePairPrecollisionalAt epsilon gamma query pair ∧
                ∃ completed,
                  Definition317GeometricPrefix (epsilon := epsilon) tau.1
                    (deleted.deletion.transportNormalizedLineLabeling labels)
                    (finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
                      (restrictTrajectory gamma query)) completed ∧
                  MoleculePrescribedGate deleted.target
                    (deleted.deletion.transportNormalizedLineLabeling labels) completed
                    (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d)
      (N := data.incidence.lineCount) positive)] with initial outside
  intro tau
  let realization := geometricRealization deleted labels hd positive tau
  have good : initial ∉ realization.exceptional := outside
  change AdmissibleTrajectory epsilon (realization.trajectory initial) ∧ _
  have actual : realization.trajectory initial = (realization.certificate initial good).trajectory :=
    realization.extendTrajectory_eq_certificate (fun state _ => state) good
  simp only [show geometricTrajectory deleted labels hd positive tau initial =
    realization.trajectory initial from rfl, actual]
  refine ⟨(realization.certificate initial good).admissible,
    fun query => (realization.certificate initial good).regularTrajectoryOn_of_notMem_exceptional
      outside query, ?_⟩
  intro query pair
  rw [(realization.certificate initial good).pairCollision_iff]
  exact and_congr_right (fun _ => allOGeometricGoverning_eq_true_iff deleted labels tau query
    ((realization.certificate initial good).history query) pair)

/-- The same geometric law has a unique certified trajectory on one
initial conull set, before all widths and all supplied certificates.
No claim is imposed on the exceptional fallback. -/
theorem ae_geometricTrajectory_unique
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (tau : PositiveLayerWidth)
        (certificate : ModifiedDynamicsCertificate epsilon
          (allOGeometricGoverning deleted labels tau) initial),
        certificate.trajectory = geometricTrajectory deleted labels hd positive tau initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d)
      (N := data.incidence.lineCount) positive)] with initial outside
  intro tau certificate
  let realization := geometricRealization deleted labels hd positive tau
  have good : initial ∉ realization.exceptional := outside
  exact (realization.trajectory_unique initial good certificate).trans
    (realization.extendTrajectory_eq_certificate (fun state _ => state) good).symm

end
end Boltzmann.HardSphere.Definition317ActualGeometricDynamics
