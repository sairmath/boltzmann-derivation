module

public import Boltzmann.Molecule.Definition93CrossBottomIncidenceProfileMeasurable
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The actual cross-bottom incidence integral in first-boundary position


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). The native residual is changed to the original first
boundary position by x1 = z7.x + timeF * (z7.v - velocity) - zeta.
This translation followed by negation preserves ordinary native volume
with coefficient one. The exact complete two-joint test, original signed
clocks, strict radial cutoff, intrinsic height sphere, inverse clock-gap
factor, positive alpha flux and first perpendicular profile are retained.

Joint measurability of the literal boundary profile is derived from the
existing actual-profile theorem before Tonelli. Different clocks are
used only to extract a finite scalar; no finite-test or finite-integral
premise is needed. No source or prescribed-boundary conditional law is
assumed or concluded by this ordinary change-of-variables identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CrossBottomIncidenceBoundaryPosition

open MeasureTheory Set FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal

noncomputable section

private theorem lintegral_position_flip {d : ℕ} (epsilon : ℝ) (center : Position d)
    (factor : ℝ≥0∞) (factorFinite : factor ≠ ∞)
    (flux : ℝ → ℝ≥0∞) (fluxFinite : ∀ alpha, flux alpha ≠ ∞)
    (f : ℝ → Position d → ℝ≥0∞) (boundary : Position d → ℝ → ℝ≥0∞)
    (hBoundary : Measurable (fun p : Position d × ℝ => boundary p.1 p.2))
    (readback : ∀ position alpha, boundary position alpha =
      if epsilon < ‖center - position‖ then
        factor * (flux alpha * f alpha (center - position)) else 0) :
    factor * (∫⁻ alpha : ℝ, flux alpha *
      ∫⁻ zeta : Position d in {zeta | epsilon < ‖zeta‖}, f alpha zeta) =
        ∫⁻ position : Position d, ∫⁻ alpha : ℝ, boundary position alpha := by
  have radialMeasurable : MeasurableSet {zeta : Position d | epsilon < ‖zeta‖} :=
    measurableSet_lt measurable_const measurable_id.norm
  calc
    _ = ∫⁻ alpha : ℝ, factor * (flux alpha *
        ∫⁻ zeta : Position d in {zeta | epsilon < ‖zeta‖}, f alpha zeta) :=
      (lintegral_const_mul' _ _ factorFinite).symm
    _ = ∫⁻ alpha : ℝ, ∫⁻ zeta : Position d,
        if epsilon < ‖zeta‖ then factor * (flux alpha * f alpha zeta) else 0 := by
      apply lintegral_congr
      intro alpha
      calc
        _ = ∫⁻ zeta : Position d in {zeta | epsilon < ‖zeta‖},
            factor * (flux alpha * f alpha zeta) := by
          rw [lintegral_const_mul' _ _ factorFinite,
            lintegral_const_mul' _ _ (fluxFinite alpha)]
        _ = _ := by
          simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
            (lintegral_indicator radialMeasurable
              (fun zeta => factor * (flux alpha * f alpha zeta))).symm
    _ = ∫⁻ alpha : ℝ, ∫⁻ position : Position d, boundary position alpha := by
      apply lintegral_congr
      intro alpha
      calc
        _ = ∫⁻ position : Position d,
            if epsilon < ‖center - position‖ then
              factor * (flux alpha * f alpha (center - position)) else 0 :=
          (lintegral_sub_left_eq_self
            (fun zeta : Position d => if epsilon < ‖zeta‖ then
              factor * (flux alpha * f alpha zeta) else 0) center).symm
        _ = _ := lintegral_congr (fun position => (readback position alpha).symm)
    _ = _ := (lintegral_lintegral_swap hBoundary.aemeasurable).symm

/-- The exact fixed-clock incidence expression is integrated in the
original first-boundary position and alpha, with no additional Jacobian. -/
theorem lintegral_incidence_eq_boundary_position
    {d : ℕ} (epsilon : ℝ) (velocity : Velocity d) (timeF timeG : ℝ)
    (different : timeF ≠ timeG) (z7 : PhasePoint d)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    let profile : Position d → ContactJoint d → ℝ≥0∞ := fun position jointG =>
      let shared := jointG.2.2.1
      ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ w : (Submodule.span ℝ
            {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
          Q (outputJoint epsilon (position, velocity) timeF
            (outputNormal omega0 velocity shared.2)
            (shared.2 + (w : Velocity d)) shared.2, jointG)
    (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
      (∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) *
        ∫⁻ zeta : Velocity d in {zeta | epsilon < ‖zeta‖},
          ENNReal.ofReal (‖zeta‖⁻¹) *
            ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
              ∫⁻ theta : Metric.sphere
                  (0 : (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                let eta := heightChart (outputNormal omega0 0 zeta)
                  (epsilon / ‖zeta‖) theta
                let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
                profile (z7.1 + timeF • (z7.2 - velocity) - zeta)
                  (forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) + sigma))
                ∂((volume : Measure (Submodule.span ℝ
                  {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)) =
      ∫⁻ position : Position d, ∫⁻ alpha : ℝ,
        let zeta := z7.1 - position + timeF • (z7.2 - velocity)
        if epsilon < ‖zeta‖ then
          (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
            (ENNReal.ofReal (max alpha 0) *
              (ENNReal.ofReal (‖zeta‖⁻¹) *
                ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                  ∫⁻ theta : Metric.sphere
                      (0 : (Submodule.span ℝ
                        {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                    let eta := heightChart (outputNormal omega0 0 zeta)
                      (epsilon / ‖zeta‖) theta
                    let sigma := (timeF - timeG)⁻¹ •
                      (epsilon • (eta : Velocity d) - zeta)
                    profile position (forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) + sigma))
                    ∂((volume : Measure (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
        else 0 := by
  let profile : Position d → ContactJoint d → ℝ≥0∞ := fun position jointG =>
    let shared := jointG.2.2.1
    ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon (position, velocity) timeF
          (outputNormal omega0 velocity shared.2)
          (shared.2 + (w : Velocity d)) shared.2, jointG)
  let center : Position d := z7.1 + timeF • (z7.2 - velocity)
  let factor : ℝ≥0∞ := (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹
  have factorFinite : factor ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr
      (pow_pos (abs_pos.mpr (sub_ne_zero.mpr different)) _)).ne'
  let f : ℝ → Position d → ℝ≥0∞ := fun alpha zeta =>
    ENNReal.ofReal (‖zeta‖⁻¹) *
      ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ
              {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
          let eta := heightChart (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta
          let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
          profile (center - zeta) (forwardJoint epsilon z7 timeG eta
            (z7.2 + alpha • (eta : Velocity d) + sigma))
          ∂((volume : Measure (Submodule.span ℝ
            {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)
  let boundary : Position d → ℝ → ℝ≥0∞ := fun position alpha =>
    let zeta := z7.1 - position + timeF • (z7.2 - velocity)
    if epsilon < ‖zeta‖ then
      factor * (ENNReal.ofReal (max alpha 0) *
        (ENNReal.ofReal (‖zeta‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            ∫⁻ theta : Metric.sphere
                (0 : (Submodule.span ℝ
                  {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
              let eta := heightChart (outputNormal omega0 0 zeta)
                (epsilon / ‖zeta‖) theta
              let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
              profile position (forwardJoint epsilon z7 timeG eta
                (z7.2 + alpha • (eta : Velocity d) + sigma))
              ∂((volume : Measure (Submodule.span ℝ
                {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
    else 0
  have hBoundary : Measurable (fun p : Position d × ℝ => boundary p.1 p.2) := by
    have input : Measurable (fun p : Position d × ℝ =>
        ((((p.1, velocity), z7), (timeF, timeG)), p.2)) := by fun_prop
    have complete :=
      CrossBottomIncidenceProfileMeasurable.measurable_boundary_incidence_profile
        epsilon omega0 hQ
    have composed := complete.comp input
    exact composed
  have readback (position : Position d) (alpha : ℝ) :
      boundary position alpha =
        if epsilon < ‖center - position‖ then
          factor * (ENNReal.ofReal (max alpha 0) * f alpha (center - position)) else 0 := by
    have displacement : z7.1 - position + timeF • (z7.2 - velocity) =
        center - position := by
      dsimp only [center]
      module
    let g : Position d → ℝ≥0∞ := fun zeta =>
      ENNReal.ofReal (‖zeta‖⁻¹) *
        ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
          ∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ
                {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
            let eta := heightChart (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta
            let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
            profile position (forwardJoint epsilon z7 timeG eta
              (z7.2 + alpha • (eta : Velocity d) + sigma))
            ∂((volume : Measure (Submodule.span ℝ
              {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)
    change (if epsilon < ‖z7.1 - position + timeF • (z7.2 - velocity)‖ then
      factor * (ENNReal.ofReal (max alpha 0) *
        g (z7.1 - position + timeF • (z7.2 - velocity))) else 0) = _
    rw [displacement]
    simp only [g, f, sub_sub_cancel]
  have law := lintegral_position_flip epsilon center factor factorFinite
    (fun alpha => ENNReal.ofReal (max alpha 0)) (fun _ => ENNReal.ofReal_ne_top)
    f boundary hBoundary readback
  exact law

end

end Boltzmann.Molecule.CrossBottomIncidenceBoundaryPosition
