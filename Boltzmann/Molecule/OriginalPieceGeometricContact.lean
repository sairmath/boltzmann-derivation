module

public import Boltzmann.Molecule.Definition317GeometricPrescriptionNaturality

/-!
# Consume a canonical original-piece test in its actual physical certificate

The complete geometric Boolean naturality theorem transports the proved
prefix/next test from canonical labels to the actual certificate's own
particle chart. The certificate's collision iff then consumes the SAME
physical precollision. Only actual closed histories are reindexed; width,
terminal, unordered pair and original molecule data are unchanged.

This is a deterministic certificate consumer. Its closed-history reader
and physical precollision are explicit inputs to be derived from the
existing whole/piece supported history. It does not assert support transfer
or add a new dynamics law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Reuse geometric Boolean naturality to express a genuine canonical
prefix/next test in the supplied actual admissible particle chart. This
also applies to the existing supported-piece admissibility/collision iff,
without requiring a second selected certificate or exceptional set. -/
theorem originalPiece_geometricNext_of_canonical
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence)
    (query : ℝ≥0) (history : TrajectoryHistory d data.incidence.lineCount query)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (targetHistory : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (same : finiteLabelHistoryEquiv
      ((MoleculeDataIso.canonicalNormalizedLineLabeling data).symm.trans labels) query history =
        targetHistory.1)
    (tested : ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau
        (MoleculeDataIso.canonicalNormalizedLineLabeling data) history completed ∧
      MoleculePrescribedGate data (MoleculeDataIso.canonicalNormalizedLineLabeling data) completed pair) :
    ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau labels targetHistory.1 completed ∧
      MoleculePrescribedGate data labels completed
        (distinctLabelPairCongr
          ((MoleculeDataIso.canonicalNormalizedLineLabeling data).symm.trans labels) pair) := by
  let canonical := MoleculeDataIso.canonicalNormalizedLineLabeling data
  let particles := canonical.symm.trans labels
  let first := (admissibleHistoryEquiv particles epsilon query).symm targetHistory
  have original : first.1 = history :=
    (finiteLabelHistoryEquiv particles query).symm_apply_eq.mpr same.symm
  have compatible (line : data.incidence.Line) :
      labels ((MoleculeDataIso.refl data).incidenceIso.lineEquiv line) = particles (canonical line) := by
    change labels line = labels (canonical.symm (canonical line))
    exact (congrArg labels (canonical.symm_apply_apply line)).symm
  have accepted : definition317GeometricGoverning tau canonical query first pair = true := by
    apply (definition317GeometricGoverning_eq_true_iff tau canonical query first pair).mpr
    rw [original]
    exact tested
  have natural := (MoleculeDataIso.refl data).definition317GeometricGoverning_particles
    tau canonical labels particles compatible query first pair
  have mapped : admissibleHistoryEquiv particles epsilon query first = targetHistory :=
    (admissibleHistoryEquiv particles epsilon query).apply_symm_apply _
  rw [mapped] at natural
  exact (definition317GeometricGoverning_eq_true_iff tau labels query targetHistory
    (distinctLabelPairCongr particles pair)).mp (natural.symm.trans accepted)

/-- A genuine canonical geometric next test, read on an actual prescribed
piece certificate's history, forces the original mapped physical collision.
Chart compatibility and admissibility of the canonical history are derived
from the real certificate. Existing Boolean naturality is reused. -/
theorem originalPiece_collision_of_canonicalGeometricNext
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence)
    {initial : Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon
      (definition317GeometricGoverning tau labels) initial)
    (query : ℝ≥0) (history : TrajectoryHistory d data.incidence.lineCount query)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (same : finiteLabelHistoryEquiv
      ((MoleculeDataIso.canonicalNormalizedLineLabeling data).symm.trans labels) query history =
        (certificate.history query).1)
    (tested : ∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau
        (MoleculeDataIso.canonicalNormalizedLineLabeling data) history completed ∧
      MoleculePrescribedGate data (MoleculeDataIso.canonicalNormalizedLineLabeling data) completed pair)
    (physical : ParticlePairPrecollisionalAt epsilon certificate.trajectory query
      (distinctLabelPairCongr
        ((MoleculeDataIso.canonicalNormalizedLineLabeling data).symm.trans labels) pair)) :
    ParticlePairCollisionAt epsilon certificate.trajectory query
      (distinctLabelPairCongr
        ((MoleculeDataIso.canonicalNormalizedLineLabeling data).symm.trans labels) pair) := by
  let particles := (MoleculeDataIso.canonicalNormalizedLineLabeling data).symm.trans labels
  have actualTest := originalPiece_geometricNext_of_canonical tau labels query history pair
    (certificate.history query) same tested
  exact (certificate.pairCollision_iff query (distinctLabelPairCongr particles pair)).mpr
    ⟨physical, (definition317GeometricGoverning_eq_true_iff tau labels query
      (certificate.history query) (distinctLabelPairCongr particles pair)).mpr actualTest⟩

end
end Boltzmann.Molecule
