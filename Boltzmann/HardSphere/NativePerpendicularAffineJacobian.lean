module

public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The native perpendicular affine Jacobian for the two original clocks



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, equations
(9.37)--(9.39), printed page 81. On the intrinsic perpendicular space at
the actual unit normal, the residual coordinate is the affine map
`sigma ↦ b + (timeF - timeG) • sigma`. Its native volume Jacobian is
exactly the inverse absolute clock-gap power with exponent `d - 1`.

The carrier is the same native orthogonal complement used by
`NativeNormalPerpendicularCoordinates.normalPerpendicularChart`, not
ambient velocity volume restricted to a hyperplane. The dimension and
Haar scaling are derived, not supplied. Both original signed clocks and
the same joint test are retained. No contact-source, sphere-height,
singular-fiber, or coarea identity is asserted. An actual unit normal
handles every natural dimension, including a zero-dimensional complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePerpendicularAffineJacobian

open MeasureTheory Module
open scoped ENNReal

noncomputable section

/-- Exact native-volume map law for the literal affine perpendicular residual.
Only the two original clocks must be different. -/
theorem map_affine_volume {d : ℕ} (eta : CollisionNormal d)
    (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (b : (Submodule.span ℝ {(eta : Velocity d)})ᗮ) :
    Measure.map
      (fun sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ =>
        b + (timeF - timeG) • sigma) volume =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ •
        (volume : Measure (Submodule.span ℝ {(eta : Velocity d)})ᗮ) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let gap := timeF - timeG
  let c : ℝ≥0∞ := (ENNReal.ofReal (|gap| ^ (d - 1)))⁻¹
  have gap_ne : gap ≠ 0 := sub_ne_zero.mpr different
  have nonzero : (eta : Velocity d) ≠ 0 := by
    intro equal
    exact zero_ne_one (by
      simpa only [equal, norm_zero] using CollisionNormal.norm_coe eta)
  have dimension := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(eta : Velocity d)})
  rw [finrank_span_singleton nonzero, finrank_euclideanSpace_fin] at dimension
  have dimensionK : Module.finrank ℝ K = d - 1 := by
    change Module.finrank ℝ (Submodule.span ℝ {(eta : Velocity d)})ᗮ = d - 1
    omega
  have scaleLaw :
      Measure.map (fun sigma : K => gap • sigma) volume = c • volume := by
    rw [Measure.map_addHaar_smul volume gap_ne, dimensionK, abs_inv, abs_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr gap_ne) (d - 1))]
  have translation := measurePreserving_add_left (volume : Measure K) b
  change Measure.map (fun sigma : K => b + gap • sigma) volume = c • volume
  calc
    _ = Measure.map (fun residual : K => b + residual)
        (Measure.map (fun sigma : K => gap • sigma) volume) :=
      (Measure.map_map translation.measurable (measurable_const_smul gap)).symm
    _ = c • volume := by
      rw [scaleLaw, Measure.map_smul _ translation.measurable.aemeasurable, translation.map_eq]

/-- Change of variables for the SAME measurable test of both the original
perpendicular coordinate and its affine residual. The lower integrals may
be infinite; no integrability or profile-finiteness premise is needed. -/
theorem lintegral_same_joint_test {d : ℕ} (eta : CollisionNormal d)
    (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (b : (Submodule.span ℝ {(eta : Velocity d)})ᗮ)
    {H : ((Submodule.span ℝ {(eta : Velocity d)})ᗮ ×
      (Submodule.span ℝ {(eta : Velocity d)})ᗮ) → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      H (sigma, b + (timeF - timeG) • sigma)) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ∫⁻ residual : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          H ((timeF - timeG)⁻¹ • (residual - b), residual) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let gap := timeF - timeG
  have gap_ne : gap ≠ 0 := sub_ne_zero.mpr different
  let test : K → ℝ≥0∞ := fun residual => H (gap⁻¹ • (residual - b), residual)
  have testMeasurable : Measurable test :=
    hH.comp (((measurable_const_smul gap⁻¹).comp
      (measurable_id.sub measurable_const)).prodMk measurable_id)
  have affineMeasurable : Measurable (fun sigma : K => b + gap • sigma) :=
    measurable_const.add (measurable_const_smul gap)
  have recovery (sigma : K) : gap⁻¹ • ((b + gap • sigma) - b) = sigma := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ gap_ne, one_smul]
  calc
    _ = ∫⁻ sigma : K, test (b + gap • sigma) := by
      apply lintegral_congr
      intro sigma
      dsimp only [test]
      rw [recovery]
    _ = ∫⁻ residual : K, test residual
        ∂Measure.map (fun sigma : K => b + gap • sigma) volume :=
      (lintegral_map testMeasurable affineMeasurable).symm
    _ = _ := by
      rw [map_affine_volume eta timeF timeG different b, lintegral_smul_measure]
      rfl

end

end Boltzmann.HardSphere.NativePerpendicularAffineJacobian
