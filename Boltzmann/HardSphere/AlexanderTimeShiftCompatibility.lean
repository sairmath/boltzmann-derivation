module

public import Boltzmann.HardSphere.BareExtendedCertificateRestart
public import Boltzmann.HardSphere.AlexanderExtendedTimeShift

/-!
# Exact compatibility of the two literal trajectory translations

The existing main-branch translation uses `time + start`, while the
Alexander construction uses `start + time`. Their paths agree at every
nonnegative time, including the incoming value at the restart endpoint.
No regularity, collision exclusion, or almost-everywhere replacement is
needed for this representation bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

/-- The Alexander add-left representation is exactly the existing
add-right trajectory translation, including its original incoming endpoint. -/
theorem alexanderRawTrajectoryTimeShift_eq_rawTrajectoryTimeShift
    {d N : ℕ} (gamma : RawTrajectory d N) (start : ℝ≥0) :
    alexanderRawTrajectoryTimeShift gamma start = rawTrajectoryTimeShift gamma start := by
  funext time
  exact congrArg gamma (add_comm start time)

end Boltzmann.HardSphere
