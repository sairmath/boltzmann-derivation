module

public import Boltzmann.HardSphere.NativeOffsetTranslation
public import Boltzmann.HardSphere.NativeAnnularHeightLimit
public import Boltzmann.HardSphere.NativeTranslatedFiberLimit

/-!
# Native equator reciprocity for compact annular paired tests


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the equator step after (9.43). This composes the actual
positive-offset incidence identity with two independently proved limits.
The translated perpendicular-fiber limit is restricted from the two-sided
real neighborhood to positive offsets; the ambient height limit uses the
same positive filter. Uniqueness of the ENNReal limit gives the identity.

The right-hand normal is literally the embedded unit vector of the native
perpendicular sphere, as proved by the exact height-chart formula at zero.
All native measures and their unnormalized masses are retained, including
the two-point perpendicular sphere in dimension two. The totalized normal
at zero velocity is unchanged.

Only continuous compact real paired tests vanishing on a positive-radius
velocity neighborhood are considered, through their ofReal values. There
is no prescribed-height conditional law, assumed measure identity, source
law or integrability premise. Extension to arbitrary measurable paired
tests, and the removal of the annular restriction, are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeAnnularEquatorIdentity

open MeasureTheory Filter Set NativeSphereExactHeightLaw ActualOutputNormal
open scoped ENNReal Topology

noncomputable section

/-- Native perpendicular integration equals ambient inverse-radius
integration against the genuine equator sphere, for the SAME compact
continuous annular paired test. The equality is obtained by a real limit,
not by inserting zero into a strictly positive-offset formula. -/
theorem lintegral_native_perpendicular_eq_equator
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d)
    {F : CollisionNormal d × Velocity d → ℝ}
    (hF : Continuous F) (hcompact : HasCompactSupport F)
    {a : ℝ} (ha : 0 < a)
    (vanishesNearZero : ∀ (n : CollisionNormal d) (z : Velocity d),
      ‖z‖ < a → F (n, z) = 0) :
    (∫⁻ eta : CollisionNormal d,
      (∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        ENNReal.ofReal (F (eta, (w : Velocity d))))
      ∂collisionSphereMeasure d) =
      ∫⁻ z : Velocity d, ENNReal.ofReal (‖z‖⁻¹) *
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
          ENNReal.ofReal (F
            (⟨((theta : (Submodule.span ℝ
                {(outputNormal n0 0 z : Velocity d)})ᗮ) : Velocity d), by
                simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                  using theta.property⟩, z))
          ∂((volume : Measure
            (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  have translatedLimit :=
    (NativeTranslatedFiberLimit.tendsto_lintegral_translated_perpendicular
      n0 hF hcompact).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have ambientLimit :=
    NativeAnnularHeightLimit.tendsto_lintegral_positive_height_to_equator
      hd n0 hF hcompact ha vanishesNearZero
  have identity :
      (∫⁻ eta : CollisionNormal d,
        (∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          ENNReal.ofReal (F (eta, (w : Velocity d))))
        ∂collisionSphereMeasure d) =
        ∫⁻ z : Velocity d, ENNReal.ofReal (‖z‖⁻¹) *
          ∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
            ENNReal.ofReal (F (heightChart (outputNormal n0 0 z) 0 theta, z))
            ∂((volume : Measure
              (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
    apply tendsto_nhds_unique_of_eventuallyEq translatedLimit ambientLimit
    filter_upwards [self_mem_nhdsWithin] with epsilon positive
    exact NativeOffsetTranslation.lintegral_translated_offset_eq_ambient
      hd n0 positive hF.measurable.ennreal_ofReal
  refine identity.trans ?_
  apply lintegral_congr
  intro z
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (‖z‖⁻¹) * value)
  apply lintegral_congr
  intro theta
  have chartZero := heightChart_coe (outputNormal n0 0 z)
    (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) theta
  have normalZero : heightChart (outputNormal n0 0 z) 0 theta =
      (⟨((theta : (Submodule.span ℝ
          {(outputNormal n0 0 z : Velocity d)})ᗮ) : Velocity d), by
          simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
            using theta.property⟩ :
        CollisionNormal d) := by
    apply Subtype.ext
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one,
      zero_smul, one_smul, zero_add] using chartZero
  rw [normalZero]

end

end Boltzmann.HardSphere.NativeAnnularEquatorIdentity
