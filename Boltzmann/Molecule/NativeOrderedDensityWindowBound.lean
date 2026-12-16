module

public import Boltzmann.Molecule.NativeJointBoundaryReordering
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Original clock windows bound the native ordered density


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
page 82, (9.44)--(9.45), with the original layer windows from (7.5).
The actual ordered density integrates the two signed clocks and the two
intrinsic native reference spheres. A finite scalar can be moved inside
these lower integrals even when the density is not measurable.

Pointwise clock-window domination then gives the exact two original
window lengths and the two separate native sphere masses. No scalar flux
is integrated again, and no sphere is normalized or assumed atomless.
The constant K may be infinite. This is a native integral implication,
not an assumed original source law or physical conditional identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeOrderedDensityWindowBound

open MeasureTheory HardSphere NativeTerminalPositionJointInverse
open NativeJointBoundaryReordering
open scoped ENNReal

noncomputable section

/-- Native clock and sphere integration of a pointwise window bound.
No measurability of D, finiteness of K, or dimension restriction is needed. -/
theorem scaled_orderedBoundaryDensity_le_clock_window {d : ℕ}
    (refF refG : CollisionNormal d) (tau : PositiveLayerWidth) (i j : ℕ)
    (c K : ℝ≥0∞) (cFinite : c ≠ ∞)
    (D : Parameters refF refG × Position d → ℝ≥0∞) :
    let clockWindow : Set (ℝ × ℝ) := {times |
      times.1 ∈ Set.Icc (((i : ℝ) - 1) * (tau.1 : ℝ)) ((i : ℝ) * (tau.1 : ℝ)) ∧
      times.2 ∈ Set.Icc (((j : ℝ) - 1) * (tau.1 : ℝ)) ((j : ℝ) * (tau.1 : ℝ))}
    (∀ q, c * D q ≤ clockWindow.indicator (fun _ => K) q.1.2.1) →
    ∀ boundary : PhasePoint d × PhasePoint d,
      c * orderedBoundaryDensity refF refG D boundary ≤
        K * (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere Set.univ *
          (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere Set.univ *
          ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
  let windowF := Set.Icc (((i : ℝ) - 1) * (tau.1 : ℝ)) ((i : ℝ) * (tau.1 : ℝ))
  let windowG := Set.Icc (((j : ℝ) - 1) * (tau.1 : ℝ)) ((j : ℝ) * (tau.1 : ℝ))
  let clockWindow := windowF ×ˢ windowG
  let clockMeasure := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let sigmaF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere
  let sigmaG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere
  let sigma := sigmaF.prod sigmaG
  change (∀ q, c * D q ≤ clockWindow.indicator (fun _ => K) q.1.2.1) →
    ∀ boundary : PhasePoint d × PhasePoint d,
      c * orderedBoundaryDensity refF refG D boundary ≤
        K * sigmaF Set.univ * sigmaG Set.univ * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  intro bound boundary
  have measurableWindow : MeasurableSet clockWindow := measurableSet_Icc.prod measurableSet_Icc
  have windowVolumeF : volume windowF = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have windowVolumeG : volume windowG = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have clockVolume : clockMeasure clockWindow = ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
    change (volume : Measure ℝ).prod (volume : Measure ℝ) (windowF ×ˢ windowG) = _
    rw [Measure.prod_prod, windowVolumeF, windowVolumeG, pow_two]
  have sphereMass : sigma Set.univ = sigmaF Set.univ * sigmaG Set.univ := by
    change (sigmaF.prod sigmaG) Set.univ = _
    rw [← Set.univ_prod_univ, Measure.prod_prod]
  change c * (∫⁻ clocks : ℝ × ℝ, ∫⁻ theta,
    D ((boundary.1, clocks, boundary.2.2, theta), boundary.2.1) ∂sigma ∂clockMeasure) ≤ _
  calc
    _ = ∫⁻ clocks : ℝ × ℝ, ∫⁻ theta,
        c * D ((boundary.1, clocks, boundary.2.2, theta), boundary.2.1)
          ∂sigma ∂clockMeasure := by
      simp_rw [lintegral_const_mul' c _ cFinite]
    _ ≤ ∫⁻ clocks : ℝ × ℝ, ∫⁻ _theta,
        clockWindow.indicator (fun _ => K) clocks ∂sigma ∂clockMeasure := by
      apply lintegral_mono
      intro clocks
      apply lintegral_mono
      intro theta
      exact bound ((boundary.1, clocks, boundary.2.2, theta), boundary.2.1)
    _ = (K * clockMeasure clockWindow) * sigma Set.univ := by
      simp_rw [lintegral_const]
      rw [lintegral_mul_const (sigma Set.univ) (measurable_const.indicator measurableWindow),
        lintegral_indicator_const measurableWindow]
    _ = _ := by
      rw [clockVolume, sphereMass]
      ac_rfl

end

end Boltzmann.Molecule.NativeOrderedDensityWindowBound
