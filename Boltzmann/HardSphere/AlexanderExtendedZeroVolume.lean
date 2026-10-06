module

public import Boltzmann.HardSphere.AlexanderExtendedZeroChronology
public import Boltzmann.HardSphere.AlexanderLocalJacobianMeasure
public import Boltzmann.HardSphere.AlexanderOriginalZeroChart
public import Boltzmann.HardSphere.AlexanderRegularFibers

/-!
# The actual E-flow measure law on its open free-flight chronology

The open domain is the genuine no-E-enabled-contact condition, allowing
overlaps and transparent outgoing contacts. Actual E-flow recognition
gives agreement with the free shear outside the proved null exceptional
set. The shear's actual derivative, determinant and inverse then give the
restricted pushforward law. No local volume premise or flow injectivity
on exceptional states is assumed.

The target is the explicit geometric free-shear image of the FULL open
domain. The asserted measure equality is exact; no pointwise equality of
this target with a raw exceptional-modified image is asserted. This is
one actual chronology patch, not the global signed integral theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The SAME actual invariant E-flow is AE measurable on its entire open
free-flight chronology and transports its restricted volume to the exact
free-shear image measure. The actual derivative has determinant one; no
measurable branch selection or local volume certificate is an input. -/
theorem aemeasurable_map_alexanderExtendedInvariantFlowMap_freeFlightDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    AEMeasurable ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T)
      (volume.restrict (extendedFreeFlightDomain ε T)) ∧
      Measure.map ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T)
        (volume.restrict (extendedFreeFlightDomain ε T)) =
        volume.restrict (configurationFreeTransport (T : ℝ) '' extendedFreeFlightDomain ε T) := by
  letI := configurationVolume_isAddHaarMeasure d N
  have shear := aemeasurable_map_restrict_eq_image_of_unitJacobian
    (volume : Measure (Boltzmann.Configuration d N))
    (f := configurationFreeTransport (T : ℝ))
    (L := fun _ => configurationFreeTransportContinuousLinearMap d N (T : ℝ))
    (isOpen_extendedFreeFlightDomain ε T).measurableSet.nullMeasurableSet
    (fun Z _ => (hasFDerivAt_configurationFreeTransport (T : ℝ) Z).hasFDerivWithinAt)
    (configurationFreeTransport_injective (T : ℝ)).injOn
    (fun _ _ => by
      change |LinearMap.det
        (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).toLinearMap| = 1
      rw [det_configurationFreeTransportContinuousLinearMap]
      norm_num)
  have same := ae_alexanderExtendedInvariantFlowMap_eq_freeTransport_on_domain (N := N) hd hε T
  exact ⟨shear.1.congr same.symm, (Measure.map_congr same).trans shear.2⟩

end Boltzmann.HardSphere
