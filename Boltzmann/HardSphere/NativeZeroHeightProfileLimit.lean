module

public import Boltzmann.HardSphere.NativeSphereExactHeightLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Order.Compact

/-!
# The actual native perpendicular-sphere profile at zero height


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the equator step following (9.43). This is a bounded
prerequisite for a genuine zero-offset limiting argument: at a fixed
normal and velocity, the existing explicit height chart converges to
the actual equator and its native profile converges by domination.

The test is real-valued and continuous; its nonnegative part is read
through ofReal. No compact-support or boundedness premise is needed,
because the fixed-velocity section is bounded on the compact ambient
unit sphere. The intrinsic perpendicular sphere retains volume.toSphere,
including its unnormalized two-point measure in dimension two.

The limiting chart at height zero is literally the embedded perpendicular
unit vector, by heightChart_coe. This is not evaluation of an almost-
everywhere height disintegration at zero, a zero-offset incidence measure
identity, or a physical conditional-source law. No such identity or
integrability hypothesis is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeZeroHeightProfileLimit

open MeasureTheory Filter Set NativeSphereExactHeightLaw
open scoped ENNReal Topology

noncomputable section

private theorem tendsto_heightChart_zero {d : ℕ} (n : CollisionNormal d)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1) :
    Tendsto (fun a : ℝ => heightChart n a theta) (𝓝 0)
      (𝓝 (heightChart n 0 theta)) := by
  apply tendsto_subtype_rng.mpr
  have formula :
      (fun a : ℝ => (heightChart n a theta : Velocity d)) =ᶠ[𝓝 0]
        (fun a : ℝ => a • (n : Velocity d) + Real.sqrt (1 - a ^ 2) •
          ((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with a ha
    exact heightChart_coe n ha theta
  have atZero := heightChart_coe n
    (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) theta
  rw [atZero]
  have continuousFormula : Continuous (fun a : ℝ =>
      a • (n : Velocity d) + Real.sqrt (1 - a ^ 2) •
        ((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)) := by
    fun_prop
  exact (continuousFormula.tendsto 0).congr' formula.symm

/-- The SAME continuous real test, converted with ofReal, has its genuine
native equator profile as the two-sided height-zero limit. The only
dimension input is the supplied unit normal; no conditional law is used. -/
theorem tendsto_lintegral_heightProfile_zero {d : ℕ} (n : CollisionNormal d)
    (z : Velocity d) {F : CollisionNormal d × Velocity d → ℝ}
    (hF : Continuous F) :
    Tendsto (fun a : ℝ =>
      ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
        ENNReal.ofReal (F (heightChart n a theta, z))
        ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere))
      (𝓝 0)
      (𝓝 (∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
        ENNReal.ofReal (F (heightChart n 0 theta, z))
        ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere))) := by
  let K := (Submodule.span ℝ {(n : Velocity d)})ᗮ
  let S := Metric.sphere (0 : K) 1
  let sigma : Measure S := (volume : Measure K).toSphere
  letI : IsFiniteMeasure sigma := by
    dsimp only [sigma]
    infer_instance
  have sectionContinuous : Continuous (fun omega : CollisionNormal d => F (omega, z)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, bounded⟩ := (isCompact_range sectionContinuous).bddAbove
  have chartMeasurable (a : ℝ) : Measurable (fun theta : S => heightChart n a theta) := by
    unfold heightChart NativeSphereSlopeCoordinates.slopeChart
    fun_prop
  have testMeasurable (a : ℝ) :
      Measurable (fun theta : S => ENNReal.ofReal (F (heightChart n a theta, z))) :=
    (hF.measurable.comp ((chartMeasurable a).prodMk measurable_const)).ennreal_ofReal
  have domination (a : ℝ) (theta : S) :
      ENNReal.ofReal (F (heightChart n a theta, z)) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (bounded (mem_range_self (heightChart n a theta)))
  have finiteBound : (∫⁻ _ : S, ENNReal.ofReal C ∂sigma) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top sigma univ)
  apply tendsto_lintegral_filter_of_dominated_convergence
    (μ := sigma) (fun _ : S => ENNReal.ofReal C)
  · exact Filter.Eventually.of_forall testMeasurable
  · exact Filter.Eventually.of_forall fun a =>
      Filter.Eventually.of_forall (domination a)
  · exact finiteBound
  · apply Filter.Eventually.of_forall
    intro theta
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((hF.tendsto (heightChart n 0 theta, z)).comp
        ((tendsto_heightChart_zero n theta).prodMk_nhds tendsto_const_nhds))

end

end Boltzmann.HardSphere.NativeZeroHeightProfileLimit
