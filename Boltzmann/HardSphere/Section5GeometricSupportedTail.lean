module

public import Boltzmann.HardSphere.Section5ActualGeometricAbsorption
public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
public import Boltzmann.HardSphere.AlexanderRelativeFreeFlight

/-!
# Exact free tail of the supported genuine geometric trajectory

On the EXISTING original mixed geometric support, absorption of the full
actual history forces the selected true geometric dynamics to have no
collision at or after its original horizon. Its genuine physical free-
flight law then integrates to the exact common free shear at every later
time, with all original particles and the original endpoint retained.
This is conditional on actual support and does not construct that support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricSupportedTail
open Classical Boltzmann.Molecule MeasureTheory
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- On ONE original-input conull set, the existing genuine geometric
support forces absence of every collision at or after the ORIGINAL closed
horizon. This follows from its own exact geometric governing law. -/
theorem ae_geometricSupport_no_collision_after_horizon
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      initial ∈ geometricReductionSupport deleted labels hd positive tau →
      ∀ query : ℝ≥0, associatedTransportTime data tau.1 ≤ query →
        ¬ CollisionAt epsilon (geometricAllOTrajectory deleted labels hd positive tau initial) query := by
  filter_upwards [Section5ActualGeometricAbsorption.ae_actualReduction_geometric_false_after_horizon
    deleted labels hd positive tau lowest,
    measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := data.incidence.lineCount) positive)]
    with initial absorbing outside
  intro supported query after collision
  obtain ⟨actual, named⟩ := supported
  let realization := geometricRealization deleted labels hd positive tau
  have good : initial ∉ realization.exceptional := outside
  let certificate := realization.certificate initial good
  have read : geometricAllOTrajectory deleted labels hd positive tau initial = certificate.trajectory :=
    (geometricAllOTrajectory_eq deleted labels hd positive tau initial).trans
      (realization.extendTrajectory_eq_certificate (fun state _ => state) good)
  obtain ⟨first, second, normal, event⟩ := collision
  let pair := distinctParticlePair first second event.precollisional.1
  have pairEvent : ParticlePairCollisionAt epsilon certificate.trajectory query pair := by
    rw [← read]
    exact ⟨first, second, normal, rfl, event⟩
  have enabled := (certificate.pairCollision_iff query pair).mp pairEvent |>.2
  have disabled := absorbing (geometricAllOTrajectory deleted labels hd positive tau initial) actual
    (geometricAllOTrajectory_zero deleted labels hd positive tau initial) named query after
    (certificate.history query) (fun time _inside => congrFun read.symm time) pair
  exact Bool.false_ne_true (disabled.symm.trans enabled)

/-- On the existing full geometric support, every later state is exactly
the free shear of the original terminal configuration. The endpoint and
all particles are included, and no replacement flow is introduced. -/
theorem ae_geometricSupport_free_tail
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      initial ∈ geometricReductionSupport deleted labels hd positive tau →
      ∀ query : ℝ≥0, associatedTransportTime data tau.1 ≤ query →
        geometricAllOTrajectory deleted labels hd positive tau initial query =
          configurationFreeTransport ((query : ℝ) - (associatedTransportTime data tau.1 : ℝ))
            (geometricAllOTrajectory deleted labels hd positive tau initial
              (associatedTransportTime data tau.1)) := by
  filter_upwards [ae_geometricSupport_no_collision_after_horizon deleted labels hd positive tau lowest,
    measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := data.incidence.lineCount) positive)]
    with initial noCollisions outside
  intro supported query after
  let realization := geometricRealization deleted labels hd positive tau
  have good : initial ∉ realization.exceptional := outside
  let certificate := realization.certificate initial good
  have read : geometricAllOTrajectory deleted labels hd positive tau initial = certificate.trajectory :=
    (geometricAllOTrajectory_eq deleted labels hd positive tau initial).trans
      (realization.extendTrajectory_eq_certificate (fun state _ => state) good)
  have none : ∀ time, associatedTransportTime data tau.1 ≤ time → time < query →
      ¬ CollisionAt epsilon certificate.trajectory time := by
    intro time afterStart _beforeEnd
    rw [← read]
    exact noCollisions supported time afterStart
  rw [read]
  exact forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
    certificate.freeFlightTrajectory after none

end
end Boltzmann.HardSphere.Section5GeometricSupportedTail
