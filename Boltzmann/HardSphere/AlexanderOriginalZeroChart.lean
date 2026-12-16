module

public import Boltzmann.HardSphere.AlexanderOriginalZeroChronology
public import Boltzmann.HardSphere.AlexanderOriginalSemigroup
public import Boltzmann.HardSphere.AlexanderBlockDeterminant

/-!+# Actual zero-collision charts on the exact original existence domain

The geometric zero-collision cell is open in Euclidean configuration space,
but the actual chosen original flow is compared with free transport only
on the exact domain where a literal original trajectory exists. The
stationary fallback outside that domain is not assigned a physical chart.

The displayed derivative is the actual free-flight linear shear. Its
determinant is computed from the triangular particle blocks and their
finite product, independently of the previously proved free-transport
measure-preservation theorem. The local derivative is within the exact
existence domain, so it can be restricted to a later conull source carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open Boltzmann.Kinetic
open scoped NNReal Topology

private def phaseFreeTransportContinuousLinearMap (d : ℕ) (t : ℝ) :
    Boltzmann.PhasePoint d →L[ℝ] Boltzmann.PhasePoint d :=
  ((ContinuousLinearMap.fst ℝ (Boltzmann.Position d) (Boltzmann.Velocity d)) +
    t • ContinuousLinearMap.snd ℝ (Boltzmann.Position d) (Boltzmann.Velocity d)).prod
      (ContinuousLinearMap.snd ℝ (Boltzmann.Position d) (Boltzmann.Velocity d))

private theorem phaseFreeTransportContinuousLinearMap_det (d : ℕ) (t : ℝ) :
    LinearMap.det (phaseFreeTransportContinuousLinearMap d t).toLinearMap = 1 := by
  rw [det_productMap_of_upper_triangular
    (phaseFreeTransportContinuousLinearMap d t).toLinearMap LinearMap.id LinearMap.id
    (fun _ _ => rfl) (fun _ => by simp [phaseFreeTransportContinuousLinearMap])]
  simp

/-- The actual free-transport derivative on the whole labeled Euclidean
configuration space. Each particle block sends `(x,v)` to `(x+t v,v)`. -/
def configurationFreeTransportContinuousLinearMap (d N : ℕ) (t : ℝ) :
    Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N :=
  ContinuousLinearMap.pi fun i : Fin N =>
    (phaseFreeTransportContinuousLinearMap d t).comp (ContinuousLinearMap.proj i)

/-- Applying the displayed linear map is exactly physical free transport,
not merely a map with the same determinant or volume behavior. -/
theorem configurationFreeTransportContinuousLinearMap_apply
    {d N : ℕ} (t : ℝ) (Z : Boltzmann.Configuration d N) :
    configurationFreeTransportContinuousLinearMap d N t Z =
      configurationFreeTransport t Z := rfl

/-- The global physical free-transport derivative is its actual linear
shear, including arbitrary real time and zero-dimensional label cases. -/
theorem hasFDerivAt_configurationFreeTransport
    {d N : ℕ} (t : ℝ) (Z : Boltzmann.Configuration d N) :
    HasFDerivAt (configurationFreeTransport t)
      (configurationFreeTransportContinuousLinearMap d N t) Z :=
  (configurationFreeTransportContinuousLinearMap d N t).hasFDerivAt

/-- The signed determinant of the actual free-flight derivative is one.
This uses triangular blocks and their finite product, not a deduction
of a Jacobian value from measure preservation. -/
theorem det_configurationFreeTransportContinuousLinearMap
    (d N : ℕ) (t : ℝ) :
    LinearMap.det (configurationFreeTransportContinuousLinearMap d N t).toLinearMap = 1 := by
  change LinearMap.det (LinearMap.pi fun i : Fin N =>
    (phaseFreeTransportContinuousLinearMap d t).toLinearMap.comp (LinearMap.proj i)) = 1
  rw [LinearMap.det_pi]
  simp [phaseFreeTransportContinuousLinearMap_det]

/-- The displayed derivative map also has the already established actual
free-flight volume law. This theorem does not supply its determinant. -/
theorem measurePreserving_configurationFreeTransportContinuousLinearMap
    (d N : ℕ) (t : ℝ) :
    MeasurePreserving (configurationFreeTransportContinuousLinearMap d N t)
      volume volume :=
  measurePreserving_configurationFreeTransport t

/-- On the exact original existence domain, the geometric zero-collision
cell forces the chosen actual flow to equal free transport at its closed
horizon endpoint. No assertion is made for the uncertified fallback. -/
theorem alexanderOriginalFlow_eq_freeTransport_of_zeroChronology
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    {Z : Boltzmann.Configuration d N} (existsPath : OriginalDynamicsExistsAt ε Z)
    (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    alexanderOriginalFlow ε T Z = configurationFreeTransport (T : ℝ) Z :=
  (alexanderOriginalTrajectory_spec existsPath).eq_freeTransport_on_Icc_of_zeroChronology
    hε separated T ⟨zero_le, le_rfl⟩

/-- The actual flow and the actual free shear agree locally within the
exact existence domain. Ambient openness supplies the neighborhood;
source existence is checked separately for every nearby configuration. -/
theorem alexanderOriginalFlow_eventuallyEq_freeTransport_of_zeroChronology
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    {Z : Boltzmann.Configuration d N}
    (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    alexanderOriginalFlow ε T =ᶠ[𝓝[{Y | OriginalDynamicsExistsAt ε Y}] Z]
      configurationFreeTransport (T : ℝ) := by
  have nearby : ∀ᶠ Y in 𝓝[{Y | OriginalDynamicsExistsAt ε Y}] Z,
      Y ∈ originalZeroCollisionChronologyDomain d N ε T :=
    mem_nhdsWithin_of_mem_nhds
      ((isOpen_originalZeroCollisionChronologyDomain d N ε T).mem_nhds separated)
  filter_upwards [nearby, eventually_mem_nhdsWithin] with Y hY existsPath
  exact alexanderOriginalFlow_eq_freeTransport_of_zeroChronology hε existsPath hY

/-- The actual original flow has the explicit free-shear derivative within
its exact forward-invariant existence domain on every geometric zero cell.
Existence at the base point is explicit, as is the positive diameter. -/
theorem hasFDerivWithinAt_alexanderOriginalFlow_of_zeroChronology
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    {Z : Boltzmann.Configuration d N} (existsPath : OriginalDynamicsExistsAt ε Z)
    (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    HasFDerivWithinAt (alexanderOriginalFlow ε T)
      (configurationFreeTransportContinuousLinearMap d N (T : ℝ))
      {Y | OriginalDynamicsExistsAt ε Y} Z :=
  (hasFDerivAt_configurationFreeTransport (T : ℝ) Z).hasFDerivWithinAt.congr_of_eventuallyEq
    (alexanderOriginalFlow_eventuallyEq_freeTransport_of_zeroChronology hε separated)
    (alexanderOriginalFlow_eq_freeTransport_of_zeroChronology hε existsPath separated)

/-- The actual zero-cell derivative and its signed determinant are
available together on the exact original existence domain. This is one
local cell, not an assumed chart for arbitrary collision histories. -/
theorem alexanderOriginalFlow_zeroChronology_derivative_and_det
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    {Z : Boltzmann.Configuration d N} (existsPath : OriginalDynamicsExistsAt ε Z)
    (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    HasFDerivWithinAt (alexanderOriginalFlow ε T)
      (configurationFreeTransportContinuousLinearMap d N (T : ℝ))
      {Y | OriginalDynamicsExistsAt ε Y} Z ∧
        LinearMap.det (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).toLinearMap = 1 :=
  ⟨hasFDerivWithinAt_alexanderOriginalFlow_of_zeroChronology hε existsPath separated,
    det_configurationFreeTransportContinuousLinearMap d N (T : ℝ)⟩

end Boltzmann.HardSphere
