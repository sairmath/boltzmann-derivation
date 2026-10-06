module

public import Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource
public import Boltzmann.Molecule.NativeTwoPartnerVelocityShear

/-!
# Native velocity transport of the complete fixed-frame paired test


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). Fix the original anchor and signed clocks,
both native reference-sphere vectors and both scalar flux parameters.
The coefficient-one native velocity shear replaces the relative
velocities by shared and terminal velocity, with the literal inverse
shared-anchor.v and terminal-shared. Native Tonelli then places the
terminal velocity outside the shared-velocity integral.

The SAME complete dependent output joints and both radius, inverse-norm
and scalar-flux weights are retained. Joint measurability is derived
from the proved fixed-frame test on its literal carrier; no integrated
profile or finiteness premise is introduced. Zero relative velocities,
reflection poles and infinite test values are retained as totalized by
the existing definitions. Hemisphere partitioning remains a separate
step. This is not a physical fixed-boundary source or fiber identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoPartnerFixedFrameVelocityIntegral

open MeasureTheory HardSphere FixedTopContactSurface
open NativeTwoPartnerFixedFrameSource NativeTwoPartnerVelocityShear
open scoped ENNReal

noncomputable section

/-- Exact native velocity transport, with terminal velocity outermost,
for the SAME complete weighted two-partner joint test. -/
theorem lintegral_fixedFrame_velocities_eq_terminal_shared {d : ℕ}
    (epsilon : ℝ) (n0 refF refG : CollisionNormal d) (anchor : PhasePoint d)
    (timeF timeG : ℝ)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (a b : ℝ) {J : ContactJoint d × ContactJoint d → ℝ≥0∞} (hJ : Measurable J) :
    let c := ENNReal.ofReal (epsilon ^ (d - 1))
    (∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d,
      c * c * ENNReal.ofReal (‖uF‖⁻¹) * ENNReal.ofReal (‖uG‖⁻¹) *
        ENNReal.ofReal a * ENNReal.ofReal b *
        J (fixedFrameJoints epsilon n0 refF refG
          (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b)))
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))) =
      ∫⁻ terminalVelocity : Velocity d, ∫⁻ shared : Velocity d,
        c * c * ENNReal.ofReal (‖shared - anchor.2‖⁻¹) *
          ENNReal.ofReal (‖terminalVelocity - shared‖⁻¹) *
          ENNReal.ofReal a * ENNReal.ofReal b *
          J (fixedFrameJoints epsilon n0 refF refG
            (anchor, (timeF, timeG), (shared - anchor.2, terminalVelocity - shared),
              (thetaF, thetaG), (a, b)))
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d)) := by
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let input : Velocity d × Velocity d → FixedFrameParameters refF refG :=
    fun p => (anchor, (timeF, timeG), p, (thetaF, thetaG), (a, b))
  let H : Velocity d × Velocity d → ℝ≥0∞ := fun p =>
    c * c * ENNReal.ofReal (‖p.1‖⁻¹) * ENNReal.ofReal (‖p.2‖⁻¹) *
      ENNReal.ofReal a * ENNReal.ofReal b *
      J (fixedFrameJoints epsilon n0 refF refG (input p))
  have inputMeasurable : Measurable input :=
    measurable_const.prodMk (measurable_const.prodMk
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  have fullMeasurable :=
    (measurable_fixedFrame_test_and_weighted_test epsilon n0 refF refG hJ).2
  have composed := fullMeasurable.comp inputMeasurable
  have hH : Measurable H := composed
  have pairedMeasurable : Measurable
      (fun p : (Velocity d × Velocity d) × (Velocity d × Velocity d) => H p.1) :=
    hH.comp measurable_fst
  have shear := lintegral_velocityShear_same_joint_test anchor pairedMeasurable
  have transported : (∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d, H (uF, uG)
      ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))) =
    ∫⁻ shared : Velocity d, ∫⁻ terminalVelocity : Velocity d,
      H (shared - anchor.2, terminalVelocity - shared)
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d)) := shear
  have inverseMeasurable : Measurable (fun p : Velocity d × Velocity d =>
      (p.1 - anchor.2, p.2 - p.1)) :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_fst)
  have transportedMeasurable := hH.comp inverseMeasurable
  have swapped := lintegral_lintegral_swap
    (μ := (volume : Measure (Velocity d))) (ν := (volume : Measure (Velocity d)))
    (f := fun shared terminalVelocity => H (shared - anchor.2, terminalVelocity - shared))
    transportedMeasurable.aemeasurable
  exact transported.trans swapped

end

end Boltzmann.Molecule.NativeTwoPartnerFixedFrameVelocityIntegral
