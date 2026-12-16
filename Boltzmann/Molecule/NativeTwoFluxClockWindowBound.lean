module

public import Boltzmann.HardSphere.NativeScalarFluxWindow
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Two positive scalar fluxes and two original clock windows


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
page 82, (9.44)--(9.45), with the original layer windows from (7.5).
Each closed clock window has native real volume tau, including layer
zero. Each positive scalar flux contributes at most (ofReal (2R))^2.
The two intrinsic perpendicular sphere masses are retained separately.

The native sphere measures are the existing finite Haar-to-sphere
measures; in dimension two their zero-sphere atoms are not discarded.
The proof only integrates constants over these spheres, and does not
even need a finiteness hypothesis. Measurability of the scalar flux
allows the constant K to be infinite. All real R are permitted.
This is only a window integration bound, not an original source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoFluxClockWindowBound

open MeasureTheory HardSphere NativeScalarFluxWindow
open scoped ENNReal

noncomputable section

/-- Exact native masses and two original layer lengths bound the two-flux
window integral. Given unit reference normals, no dimension restriction,
positivity of R, or finiteness of K is needed. -/
theorem lintegral_two_flux_clock_windows_le {d : ℕ}
    (refF refG : CollisionNormal d) (tau : PositiveLayerWidth)
    (i j : ℕ) (R : ℝ) (K : ℝ≥0∞) :
    let windowF := Set.Icc (((i : ℝ) - 1) * (tau.1 : ℝ)) ((i : ℝ) * (tau.1 : ℝ))
    let windowG := Set.Icc (((j : ℝ) - 1) * (tau.1 : ℝ)) ((j : ℝ) * (tau.1 : ℝ))
    let scalarWindow := {a : ℝ | |a| ≤ 2 * R}
    let sigmaF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere
    let sigmaG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere
    (∫⁻ _timeF : ℝ in windowF, ∫⁻ _timeG : ℝ in windowG,
      ∫⁻ _thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
      ∫⁻ _thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
      ∫⁻ a : ℝ in scalarWindow, ∫⁻ b : ℝ in scalarWindow,
        K * ENNReal.ofReal a * ENNReal.ofReal b
          ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
          ∂sigmaG ∂sigmaF ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)) ≤
      K * sigmaF Set.univ * sigmaG Set.univ * ENNReal.ofReal (2 * R) ^ 4 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
  let windowF := Set.Icc (((i : ℝ) - 1) * (tau.1 : ℝ)) ((i : ℝ) * (tau.1 : ℝ))
  let windowG := Set.Icc (((j : ℝ) - 1) * (tau.1 : ℝ)) ((j : ℝ) * (tau.1 : ℝ))
  let scalarWindow := {a : ℝ | |a| ≤ 2 * R}
  let sigmaF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere
  let sigmaG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere
  let U := ENNReal.ofReal (2 * R)
  let scalarIntegral := ∫⁻ a : ℝ in scalarWindow, ENNReal.ofReal a
  have measurableFlux : Measurable (fun a : ℝ => ENNReal.ofReal a) :=
    measurable_id.ennreal_ofReal
  have weightedFlux : Measurable (fun a : ℝ => K * ENNReal.ofReal a) :=
    measurable_const.mul measurableFlux
  have scalarBound : scalarIntegral ≤ U ^ 2 :=
    lintegral_ofReal_on_abs_window_le_square R
  have twoFlux : (∫⁻ a : ℝ in scalarWindow, ∫⁻ b : ℝ in scalarWindow,
      K * ENNReal.ofReal a * ENNReal.ofReal b) ≤ K * U ^ 4 := by
    calc
      _ = ∫⁻ a : ℝ in scalarWindow, (K * ENNReal.ofReal a) * scalarIntegral := by
        apply lintegral_congr
        intro a
        exact lintegral_const_mul (K * ENNReal.ofReal a) measurableFlux
      _ = (K * scalarIntegral) * scalarIntegral := by
        rw [lintegral_mul_const scalarIntegral weightedFlux,
          lintegral_const_mul K measurableFlux]
      _ ≤ (K * U ^ 2) * U ^ 2 :=
        mul_le_mul' (mul_le_mul' le_rfl scalarBound) scalarBound
      _ = K * U ^ 4 := by rw [mul_assoc, ← pow_add]
  have windowVolumeF : volume windowF = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have windowVolumeG : volume windowG = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  change (∫⁻ _timeF : ℝ in windowF, ∫⁻ _timeG : ℝ in windowG,
    ∫⁻ _thetaF, ∫⁻ _thetaG, ∫⁻ a : ℝ in scalarWindow, ∫⁻ b : ℝ in scalarWindow,
      K * ENNReal.ofReal a * ENNReal.ofReal b
        ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)
        ∂sigmaG ∂sigmaF ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)) ≤ _
  calc
    _ ≤ ∫⁻ _timeF : ℝ in windowF, ∫⁻ _timeG : ℝ in windowG,
        ∫⁻ _thetaF, ∫⁻ _thetaG, K * U ^ 4
          ∂sigmaG ∂sigmaF ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) := by
      apply lintegral_mono
      intro timeF
      apply lintegral_mono
      intro timeG
      apply lintegral_mono
      intro thetaF
      apply lintegral_mono
      intro thetaG
      exact twoFlux
    _ = (((K * U ^ 4) * sigmaG Set.univ) * sigmaF Set.univ) *
        volume windowG * volume windowF := by
      simp only [lintegral_const, Measure.restrict_apply_univ]
    _ = _ := by
      rw [windowVolumeG, windowVolumeF, pow_two]
      dsimp only [U, sigmaF, sigmaG]
      ac_rfl

end

end Boltzmann.Molecule.NativeTwoFluxClockWindowBound
