module

public import Boltzmann.HardSphere.NativePuncturedEquatorMeasure

/-!
# Full native equator incidence equality and arbitrary paired tests


Locked arXiv:2408.07818v3, P9.3(2), Case 3, printed page 82,
the equator step between (9.44) and (9.45). Equality on the literal
punctured paired subtype is extended to the full paired space using
the separately proved zero-velocity nullity of each actual measure.
The left nullity uses positive perpendicular Lebesgue dimension; the
right nullity uses the genuine inverse-radius density at zero.

Mapping the equal subtype comaps gives equality of restrictions.
The actual null complements remove both restrictions, without any
support-to-measure inference. The two exact pushforward test formulas
then give reciprocity for every measurable nonnegative paired test,
including infinite values and with no compactness or annular premise.

All native measures and the same paired observable are retained,
including the dimension-two atomic perpendicular sphere. This does
not establish the physical prescribed-boundary substitution, the
Case 3 Jacobian estimate, or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeEquatorMeasureIdentity

open MeasureTheory Set NativeZeroOffsetLeftMeasure NativeZeroOffsetRightMeasure
open ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Equality of the actual full paired incidence measures follows from
punctured equality and their separate actual null zero-velocity fibers. -/
theorem incidenceMeasure_eq_rightIncidenceMeasure
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d) :
    incidenceMeasure n0 = rightIncidenceMeasure n0 := by
  let X := CollisionNormal d × Velocity d
  let U : Set X := {p | p.2 ≠ 0}
  have measurableU : MeasurableSet U :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl.measurableSet
  have leftAE : ∀ᵐ p ∂incidenceMeasure n0, p ∈ U := by
    rw [ae_iff]
    simpa only [U, Set.mem_ofPred_eq, not_not] using
      incidenceMeasure_zero_velocity hd n0
  have rightAE : ∀ᵐ p ∂rightIncidenceMeasure n0, p ∈ U := by
    rw [ae_iff]
    simpa only [U, Set.mem_ofPred_eq, not_not] using
      rightIncidenceMeasure_zeroVelocity n0
  have restricted := congrArg
    (fun mu : Measure U => mu.map (Subtype.val : U → X))
    (NativePuncturedEquatorMeasure.comap_incidenceMeasure_eq_rightIncidenceMeasure hd n0)
  rw [map_comap_subtype_coe measurableU,
    map_comap_subtype_coe measurableU,
    Measure.restrict_eq_self_of_ae_mem leftAE,
    Measure.restrict_eq_self_of_ae_mem rightAE] at restricted
  exact restricted

/-- Full native equator reciprocity for the SAME arbitrary measurable
paired ENNReal test. No compactness, annular gap or finiteness is assumed. -/
theorem lintegral_native_perpendicular_eq_equator
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ eta : CollisionNormal d,
      (∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (eta, (w : Velocity d))) ∂collisionSphereMeasure d) =
      ∫⁻ z : Velocity d, ENNReal.ofReal (‖z‖⁻¹) *
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
          F (⟨((theta : (Submodule.span ℝ
              {(outputNormal n0 0 z : Velocity d)})ᗮ) : Velocity d), by
              simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                using theta.property⟩, z)
          ∂((volume : Measure
            (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  rw [← lintegral_incidenceMeasure n0 hF,
    incidenceMeasure_eq_rightIncidenceMeasure hd n0]
  exact lintegral_rightIncidenceMeasure n0 hF

end

end Boltzmann.HardSphere.NativeEquatorMeasureIdentity
