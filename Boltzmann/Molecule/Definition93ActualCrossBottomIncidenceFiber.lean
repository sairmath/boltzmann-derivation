module

public import Boltzmann.HardSphere.NativeIncidenceFiberReadback
public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates

/-!
# The native incidence fiber recovers the prescribed first anchor


Locked arXiv:2408.07818v3, P9.3(2), Case 2, printed81, (9.38)--(9.40).
Use the actual height-chart fiber at the original fixed displacement zeta.
The reconstructed second incoming velocity is passed through the original
forward C joint. Its actual shared phase has zero first-contact residual,
so its recovered first anchor is exactly the prescribed first phase.
Neither alignment nor residual vanishing is assumed. This pointwise
identity does not assert a physical conditional-measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossBottomIncidenceFiber

open Set OpposedCCCrossBottomResidual FixedTopContactSurface
open HardSphere.NativeSphereExactHeightLaw HardSphere.ActualOutputNormal
open HardSphere.NativeNormalPerpendicularCoordinates

noncomputable section

/-- The original second C joint, evaluated at the actual native incidence
fiber, recovers the prescribed first anchor and the original flux scalar. -/
theorem forwardJoint_prescribed_anchor_readbacks {d : ℕ}
    (n0 : HardSphere.CollisionNormal d) {epsilon : ℝ} (he : 0 < epsilon)
    (z1 z7 : PhasePoint d) (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (hz : epsilon < ‖z7.1 - z1.1 + timeF • (z7.2 - z1.2)‖)
    (theta : Metric.sphere
      (0 : (Submodule.span ℝ {(outputNormal n0 0
        (z7.1 - z1.1 + timeF • (z7.2 - z1.2)) : Velocity d)})ᗮ) 1)
    (alpha : ℝ) :
    let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
    let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
    let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
    let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
    let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
    inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha ∧
      shared.2 = z7.2 + sigma ∧
      shared.1 - z1.1 + timeF • (shared.2 - z1.2) = 0 ∧
      (shared.1 + timeF • (shared.2 - z1.2), z1.2) = z1 := by
  let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
  let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
  let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
  let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
  let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
  have fiber := HardSphere.NativeIncidenceFiberReadback.height_fiber_readbacks
    n0 he timeF timeG different zeta hz theta
  have member : sigma ∈ (Submodule.span ℝ {(eta : Velocity d)})ᗮ := fiber.2.1
  let nativeSigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ := ⟨sigma, member⟩
  have scalar : inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha := by
    have read := normalPerpendicularChart_symm_fst z7.2 eta
      (normalPerpendicularChart z7.2 eta (alpha, nativeSigma))
    rw [MeasurableEquiv.symm_apply_apply, normalPerpendicularChart_apply] at read
    exact read.symm
  have originalSigma : v6 - z7.2 -
      inner ℝ (v6 - z7.2) (eta : Velocity d) • (eta : Velocity d) = sigma := by
    rw [scalar]
    dsimp only [v6]
    module
  have actual := actual_first_residual_coordinates he z1 z7 timeF timeG eta v6
  have velocity : shared.2 = z7.2 + sigma := by
    simpa only [originalSigma] using actual.2.1
  have residual : shared.1 - z1.1 + timeF • (shared.2 - z1.2) = 0 := by
    have read := actual.2.2.2.1
    rw [originalSigma] at read
    have recovery : epsilon • (eta : Velocity d) - (timeF - timeG) • sigma = zeta :=
      fiber.2.2
    calc
      _ = zeta - epsilon • (eta : Velocity d) + (timeF - timeG) • sigma := read
      _ = 0 := by rw [← recovery]; module
  refine ⟨scalar, velocity, residual, ?_⟩
  apply Prod.ext
  · have read : shared.1 + timeF • (shared.2 - z1.2) - z1.1 = 0 := by
      calc
        _ = shared.1 - z1.1 + timeF • (shared.2 - z1.2) := by module
        _ = 0 := residual
    exact sub_eq_zero.mp read
  · rfl

end

end Boltzmann.Molecule.ActualCrossBottomIncidenceFiber
