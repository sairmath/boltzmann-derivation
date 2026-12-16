module

public import Boltzmann.HardSphere.NativeIncidenceHomogeneousSlab
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Boltzmann.HardSphere.NativeRadialSlabHeight
public import Boltzmann.HardSphere.NativeRadialHeightSlabComposition
public import Boltzmann.Molecule.Definition73RadialContactMeasure

/-!
# Exact native unit-offset incidence in polar-height coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). The actual ordinary homogeneous slab is evaluated using
the existing public native polar map, the actual full height-chart test,
and the proved scalar radial-height composition. Only the previously
proved finite positive offsetMass is cancelled.

Both sphere measures are their original unnormalized native measures;
the perpendicular measure is intrinsic, including the two-point sphere
when d = 2. Joint height-profile measurability is derived for the SAME
paired test F. Its values and all integrals may be infinite. No prescribed
height conditional law, ambient almost-everywhere restriction, source
identity, extra profile hypothesis, epsilon, or clock gap is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeUnitOffsetPolarIncidence

open MeasureTheory Set NativeOffsetHomogeneousSlice NativeSphereExactHeightLaw
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_native_polar {d : ℕ} (hd : 0 < d)
    {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ z : Velocity d, Q z) =
      ∫⁻ n, (∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (r ^ (d - 1)) * Q (r • (n : Velocity d)))
        ∂collisionSphereMeasure d := by
  have hPolar : Measurable (fun p : CollisionNormal d × Ioi (0 : ℝ) =>
      Q (p.2.1 • (p.1 : Velocity d))) := hQ.comp (by fun_prop)
  rw [← (Boltzmann.Molecule.measurePreserving_definition73Polar hd).lintegral_comp hQ,
    lintegral_prod _ hPolar.aemeasurable]
  apply lintegral_congr
  intro n
  have hRadial : Measurable (fun r : Ioi (0 : ℝ) =>
      Q (r.1 • (n : Velocity d))) := hQ.comp (by fun_prop)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hRadial]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * Q (r • (n : Velocity d)))

private theorem measurable_fixed_height_profile {d : ℕ}
    (n : CollisionNormal d) {F : CollisionNormal d × Velocity d → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun a : ℝ =>
      ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
        F (heightChart n a theta, a⁻¹ • (n : Velocity d))
        ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere)) := by
  let S := Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1
  have chart : Measurable (fun p : ℝ × S => heightChart n p.1 p.2) := by
    unfold heightChart NativeSphereSlopeCoordinates.slopeChart
    fun_prop
  have input : Measurable (fun p : ℝ × S =>
      (heightChart n p.1 p.2, p.1⁻¹ • (n : Velocity d))) :=
    chart.prodMk (measurable_fst.inv.smul measurable_const)
  exact (hF.comp input).lintegral_prod_right'

set_option maxHeartbeats 800000 in
/-- Exact native incidence at unit offset, with the complete paired test
retained, expressed in the original polar radius and intrinsic angle. -/
theorem lintegral_unit_offset_eq_polar_height
    {d : ℕ} (hd : 2 ≤ d)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ eta, ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      F (eta, (eta : Velocity d) + (sigma : Velocity d))
      ∂(volume : Measure (Submodule.span ℝ {(eta : Velocity d)})ᗮ)
      ∂collisionSphereMeasure d) =
      ∫⁻ n, (∫⁻ R : ℝ in Ioi 1,
        ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
          ENNReal.ofReal (R ^ ((d : ℝ) - 2)) *
            ENNReal.ofReal ((1 - (R⁻¹) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
              F (heightChart n (R⁻¹) theta, R • (n : Velocity d))
          ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere))
        ∂collisionSphereMeasure d := by
  let G : Velocity d × CollisionNormal d → ℝ≥0∞ := fun p =>
    if inner ℝ p.1 (p.2 : Velocity d) ∈ Ioo 1 2 then
      F (p.2, (inner ℝ p.1 (p.2 : Velocity d))⁻¹ • p.1) else 0
  have scalarMeasurable : Measurable
      (fun p : Velocity d × CollisionNormal d => inner ℝ p.1 (p.2 : Velocity d)) :=
    by fun_prop
  have hG : Measurable G := by
    apply Measurable.ite (scalarMeasurable measurableSet_Ioo)
    · exact hF.comp (measurable_snd.prodMk (scalarMeasurable.inv.smul measurable_fst))
    · exact measurable_const
  let Q : Velocity d → ℝ≥0∞ := fun z => ∫⁻ eta, G (z, eta) ∂collisionSphereMeasure d
  have hQ : Measurable Q := hG.lintegral_prod_right' (ν := collisionSphereMeasure d)
  let J : CollisionNormal d → ℝ → ℝ≥0∞ := fun n a =>
    ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
      F (heightChart n a theta, a⁻¹ • (n : Velocity d))
      ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere)
  have slice (n : CollisionNormal d) (r : ℝ) (hr : 0 < r) :
      Q (r • (n : Velocity d)) =
        ∫⁻ a : ℝ in Ioo (-1) 1,
          ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a) * J n a := by
    have height := NativeRadialSlabHeight.lintegral_radial_slab_eq_height hd n hr hF
    refine height.trans ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro a _ha
    by_cases cutoff : r * a ∈ Ioo (1 : ℝ) 2
    · simp only [ite_eq_left cutoff, Set.indicator_of_mem cutoff, mul_one]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · simp only [ite_eq_right cutoff, Set.indicator_of_notMem cutoff, mul_zero,
        lintegral_zero, zero_mul]
  have radial (n : CollisionNormal d) :
      (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) * Q (r • (n : Velocity d))) =
        offsetMass d * ∫⁻ R : ℝ in Ioi 1,
          ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
            ENNReal.ofReal (R ^ ((d : ℝ) - 2)) *
              ENNReal.ofReal ((1 - (R⁻¹) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                F (heightChart n (R⁻¹) theta, R • (n : Velocity d))
            ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere) := by
    have hJn : Measurable (J n) := measurable_fixed_height_profile n hF
    calc
      _ = ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ a : ℝ in Ioo (-1) 1,
            ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) *
              (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a) * J n a := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [slice n r hr]
      _ = offsetMass d * ∫⁻ R : ℝ in Ioi 1,
          ENNReal.ofReal (R ^ ((d : ℝ) - 2)) *
            ENNReal.ofReal ((1 - (R⁻¹) ^ 2) ^ (((d : ℝ) - 3) / 2)) * J n (R⁻¹) :=
        NativeRadialHeightSlabComposition.lintegral_radial_height_slab_eq_reciprocal hd hJn
      _ = _ := by
        congr 1
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro R _hR
        dsimp only [J]
        rw [inv_inv]
        exact (lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm
  have massBounds := one_le_offsetMass_and_lt_top d
  have massNonzero : offsetMass d ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one massBounds.1)
  have massFinite : offsetMass d ≠ ∞ := massBounds.2.ne
  apply (ENNReal.mul_right_inj massNonzero massFinite).mp
  calc
    _ = ∫⁻ z : Velocity d, Q z :=
      NativeIncidenceHomogeneousSlab.offsetMass_mul_incidence_eq_ambient_slab hF
    _ = ∫⁻ n, (∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (r ^ (d - 1)) * Q (r • (n : Velocity d)))
        ∂collisionSphereMeasure d := lintegral_native_polar (by omega) hQ
    _ = ∫⁻ n, (offsetMass d * ∫⁻ R : ℝ in Ioi 1,
        ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
          ENNReal.ofReal (R ^ ((d : ℝ) - 2)) *
            ENNReal.ofReal ((1 - (R⁻¹) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
              F (heightChart n (R⁻¹) theta, R • (n : Velocity d))
          ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere))
        ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro n
      exact radial n
    _ = _ := lintegral_const_mul' _ _ massFinite

end

end Boltzmann.HardSphere.NativeUnitOffsetPolarIncidence
