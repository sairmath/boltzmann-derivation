module

public import Boltzmann.Molecule.NativePositionResidualReadback

/-!
# The literal terminal position after the native velocity shear


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45). Shared and terminal velocities determine
the original partner relative velocities shared-initial.v and
terminal-shared. Substituting these exact differences in both complete
output joints gives the terminal position below, with both native
normal shifts and the original signed clocks. The scalar fluxes cancel
only in this boundary coordinate, not in the complete joints or tests.

Subtracting an arbitrary terminal position gives precisely the signed
clock gap times the existing actual residual map. This pointwise bridge
does not identify an original fixed-boundary conditional measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTerminalPositionMap

open HardSphere MeasurableNormalReflection ActualOutputNormal
open NativePositionResidualDerivative NativePositionResidualReadback
open FixedTopContactSurface SlotZeroOutputJoint NativeTwoPartnerBoundaryReadback

noncomputable section

/-- The actual terminal position, expressed using the shared and terminal
velocities and the unchanged native frame images. -/
def terminalPositionMap {d : ℕ} (n0 refF refG : CollisionNormal d)
    (epsilon timeF timeG : ℝ) (initial : PhasePoint d)
    (terminalVelocity thetaF thetaG shared : Velocity d) : Velocity d :=
  initial.1 + epsilon •
      (normalReflection refF (outputNormal n0 0 (shared - initial.2)) thetaF) -
    timeF • (shared - initial.2) + epsilon •
      (normalReflection refG (outputNormal n0 0 (terminalVelocity - shared)) thetaG) -
    timeG • (terminalVelocity - shared)

/-- Both complete original output joints realize the position map and
the literal shared/terminal velocities. Neither scalar flux is removed
from the joints. -/
theorem two_outputJoint_partner_boundary_readback
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial : PhasePoint d) (shared terminalVelocity : Velocity d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (a b : ℝ) :
    let omegaF := frameNormal n0 refF (shared - initial.2) thetaF
    let omegaG := frameNormal n0 refG (terminalVelocity - shared) thetaG
    let first := outputJoint epsilon initial timeF omegaF
      (initial.2 + a • (omegaF : Velocity d) + (shared - initial.2))
      (initial.2 + a • (omegaF : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG omegaG
      (first.2.1.2.2 + b • (omegaG : Velocity d) + (terminalVelocity - shared))
      (first.2.1.2.2 + b • (omegaG : Velocity d))
    first.2.1.2.2 = shared ∧
      second.2.1.2 =
        (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) shared,
          terminalVelocity) := by
  dsimp only
  constructor
  · rw [bottomSecond_outputJoint_partner]
    dsimp only
    abel
  · rw [bottomSecond_two_outputJoint_partner]
    apply Prod.ext
    · rfl
    · dsimp only
      abel

/-- The same actual terminal-position map is the signed clock multiple
of the residual centered at any prescribed terminal phase. -/
theorem terminalPositionMap_sub_eq_clock_smul_nativeResidualMap
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (gap : timeG - timeF ≠ 0) (initial terminal : PhasePoint d)
    (thetaF thetaG shared : Velocity d) :
    terminalPositionMap n0 refF refG epsilon timeF timeG initial terminal.2
        thetaF thetaG shared - terminal.1 =
      (timeG - timeF) • nativeResidualMap n0 refF refG epsilon timeF timeG
        initial terminal thetaF thetaG shared := by
  rw [clock_smul_nativeResidualMap_eq n0 refF refG epsilon timeF timeG gap]
  dsimp only [terminalPositionMap]
  module

end

end Boltzmann.Molecule.NativeTerminalPositionMap
