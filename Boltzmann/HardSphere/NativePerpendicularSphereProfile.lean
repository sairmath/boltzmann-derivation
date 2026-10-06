module

public import Boltzmann.HardSphere.MeasurableNormalReflection
public import Boltzmann.HardSphere.NativeSphereExactHeightLaw

/-!
# Native varying-perpendicular-sphere profiles


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). The actual normal reflection restricts to a measurable
equivalence of the intrinsic perpendicular unit spheres. Its native
`volume.toSphere` law follows from the Haar cone formula and the proved
perpendicular linear isometry, with coefficient one.

Transport to one fixed reference sphere then proves joint measurability
of the SAME arbitrary nonnegative test, including infinite profiles and
arbitrary passive measurable parameters. The final theorem retains the
existing total height chart and its normal and height parameters. No
measurable-family, finite-profile, conditional-source, or prescribed-
height measure identity is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePerpendicularSphereProfile

open MeasureTheory Set Metric Module MeasurableNormalReflection
open NativeSphereExactHeightLaw NativeSphereSlopeCoordinates
open scoped ENNReal Pointwise

noncomputable section

/-- The actual perpendicular reflection restricts to the intrinsic unit
spheres, retaining both literal native subspace carriers. -/
def perpendicularSphereReflection {d : ℕ} (omega0 omega : CollisionNormal d) :
    Metric.sphere (0 : (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ) 1 ≃ᵐ
      Metric.sphere (0 : (Submodule.span ℝ {(omega : Velocity d)})ᗮ) 1 where
  toFun theta := ⟨perpendicularReflection omega0 omega theta, by
    rw [mem_sphere_zero_iff_norm, (perpendicularReflection omega0 omega).norm_map]
    exact mem_sphere_zero_iff_norm.mp theta.property⟩
  invFun theta := ⟨(perpendicularReflection omega0 omega).symm theta, by
    rw [mem_sphere_zero_iff_norm, (perpendicularReflection omega0 omega).symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp theta.property⟩
  left_inv theta := by
    apply Subtype.ext
    exact (perpendicularReflection omega0 omega).symm_apply_apply theta
  right_inv theta := by
    apply Subtype.ext
    exact (perpendicularReflection omega0 omega).apply_symm_apply theta
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact (perpendicularReflection omega0 omega).continuous.measurable.comp measurable_subtype_coe
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact (perpendicularReflection omega0 omega).symm.continuous.measurable.comp measurable_subtype_coe

private theorem cone_preimage_perpendicularSphereReflection {d : ℕ}
    (omega0 omega : CollisionNormal d)
    (s : Set (Metric.sphere (0 : (Submodule.span ℝ {(omega : Velocity d)})ᗮ) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val ''
      (perpendicularSphereReflection omega0 omega ⁻¹' s)) =
      perpendicularReflection omega0 omega ⁻¹'
        (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  let R := perpendicularReflection omega0 omega
  let e := perpendicularSphereReflection omega0 omega
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨theta, htheta, rfl⟩, rfl⟩
    exact ⟨r, hr, R theta, ⟨e theta, htheta, rfl⟩,
      (R.map_smul r theta).symm⟩
  · rintro ⟨r, hr, _, ⟨theta, htheta, rfl⟩, hx⟩
    refine ⟨r, hr, R.symm theta, ⟨e.symm theta, ?_, rfl⟩, ?_⟩
    · change e (e.symm theta) ∈ s
      simpa only [MeasurableEquiv.apply_symm_apply] using htheta
    · apply R.injective
      rw [R.map_smul, R.apply_symm_apply]
      exact hx

/-- Native perpendicular sphere transport has coefficient one. The proof
uses the actual Haar-to-sphere cone formula, not a supplied surface law. -/
theorem measurePreserving_perpendicularSphereReflection {d : ℕ}
    (omega0 omega : CollisionNormal d) :
    MeasurePreserving (perpendicularSphereReflection omega0 omega)
      ((volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere)
      ((volume : Measure (Submodule.span ℝ {(omega : Velocity d)})ᗮ).toSphere) := by
  let R := perpendicularReflection omega0 omega
  let e := perpendicularSphereReflection omega0 omega
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply e.measurable hs,
    Measure.toSphere_apply' _ (e.measurable hs), Measure.toSphere_apply' _ hs,
    cone_preimage_perpendicularSphereReflection omega0 omega,
    R.toLinearEquiv.finrank_eq]
  congr 1
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-- An arbitrary passive measurable parameter and the actual varying
normal may remain in a native perpendicular-sphere test. Its profile is
jointly measurable, without any profile-finiteness assumption. -/
theorem measurable_parameterized_nativePerpendicularSphereProfile
    {P : Type*} [MeasurableSpace P] {d : ℕ}
    {J : P × (CollisionNormal d × Velocity d) → ℝ≥0∞} (hJ : Measurable J) :
    Measurable (fun p : P × CollisionNormal d =>
      ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ) 1,
        J (p.1, (p.2, ((theta : (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ) :
          Velocity d)))
        ∂((volume : Measure (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ).toSphere)) := by
  classical
  by_cases hd : 0 < d
  · let omega0 := referenceNormal hd
    let K := (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
    let S := Metric.sphere (0 : K) 1
    have reflectionInput : Measurable
        (fun p : (P × CollisionNormal d) × S => (p.1.2, (p.2 : K))) := by
      fun_prop
    have reflected := (measurable_perpendicularReflection omega0).comp reflectionInput
    have testInput : Measurable (fun p : (P × CollisionNormal d) × S =>
        (p.1.1, (p.1.2,
          (perpendicularReflection omega0 p.1.2 (p.2 : K) : Velocity d)))) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk reflected)
    have testMeasurable := hJ.comp testInput
    have integrated := testMeasurable.lintegral_prod_right'
      (ν := (volume : Measure K).toSphere)
    have same :
        (fun p : P × CollisionNormal d =>
          ∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ) 1,
            J (p.1, (p.2, ((theta : (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ) :
              Velocity d)))
            ∂((volume : Measure (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ).toSphere)) =
        (fun p : P × CollisionNormal d => ∫⁻ theta : S,
          J (p.1, (p.2, (perpendicularReflection omega0 p.2 (theta : K) : Velocity d)))
          ∂((volume : Measure K).toSphere)) := by
      funext p
      exact MeasurePreserving.lintegral_map_equiv
        (fun theta : Metric.sphere
            (0 : (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ) 1 =>
          J (p.1, (p.2, ((theta : (Submodule.span ℝ {(p.2 : Velocity d)})ᗮ) :
            Velocity d))))
        (perpendicularSphereReflection omega0 p.2)
        (measurePreserving_perpendicularSphereReflection omega0 p.2)
    rw [same]
    exact integrated
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    letI : IsEmpty (CollisionNormal 0) := ⟨fun omega => by
      have zeroVector : (omega : Velocity 0) = 0 := Subsingleton.elim _ _
      exact zero_ne_one (by
        simpa only [zeroVector, norm_zero] using CollisionNormal.norm_coe omega)⟩
    exact measurable_of_empty _

private theorem measurable_reflected_heightChart {d : ℕ}
    (omega0 : CollisionNormal d) :
    Measurable (fun p : (CollisionNormal d × ℝ) ×
        Metric.sphere (0 : (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ) 1 =>
      heightChart p.1.1 p.1.2 (perpendicularSphereReflection omega0 p.1.1 p.2)) := by
  let K := (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
  let S := Metric.sphere (0 : K) 1
  let u : (CollisionNormal d × ℝ) × S → ℝ :=
    fun p => p.1.2 / Real.sqrt (1 - p.1.2 ^ 2)
  have hu : Measurable u := by dsimp only [u]; fun_prop
  have reflectionInput : Measurable
      (fun p : (CollisionNormal d × ℝ) × S => (p.1.1, (p.2 : K))) := by
    fun_prop
  have reflected := (measurable_perpendicularReflection omega0).comp reflectionInput
  have normalMeasurable : Measurable
      (fun p : (CollisionNormal d × ℝ) × S => (p.1.1 : Velocity d)) := by
    fun_prop
  have coefficient : Measurable (fun p : (CollisionNormal d × ℝ) × S =>
      (Real.sqrt (1 + (u p) ^ 2))⁻¹) := by fun_prop
  have formula := coefficient.smul ((hu.smul normalMeasurable).add reflected)
  unfold heightChart slopeChart
  exact formula.subtype_mk

/-- Joint measurability of the actual native height-chart profile, retaining
the passive parameter, original normal, scalar height and decoded normal.
The total chart is used here; no fixed-height conditional law is asserted. -/
theorem measurable_parameterized_heightProfile
    {P : Type*} [MeasurableSpace P] {d : ℕ}
    {J : P × (CollisionNormal d × ℝ × CollisionNormal d) → ℝ≥0∞}
    (hJ : Measurable J) :
    Measurable (fun p : P × (CollisionNormal d × ℝ) =>
      ∫⁻ theta : Metric.sphere
          (0 : (Submodule.span ℝ {(p.2.1 : Velocity d)})ᗮ) 1,
        J (p.1, (p.2.1, p.2.2, heightChart p.2.1 p.2.2 theta))
        ∂((volume : Measure (Submodule.span ℝ {(p.2.1 : Velocity d)})ᗮ).toSphere)) := by
  classical
  by_cases hd : 0 < d
  · let omega0 := referenceNormal hd
    let K := (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
    let S := Metric.sphere (0 : K) 1
    have chartInput : Measurable
        (fun p : (P × (CollisionNormal d × ℝ)) × S => (p.1.2, p.2)) := by
      fun_prop
    have chartMeasurable := (measurable_reflected_heightChart omega0).comp chartInput
    have testInput : Measurable (fun p : (P × (CollisionNormal d × ℝ)) × S =>
        (p.1.1, (p.1.2.1, p.1.2.2,
          heightChart p.1.2.1 p.1.2.2
            (perpendicularSphereReflection omega0 p.1.2.1 p.2)))) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.prodMk chartMeasurable))
    have testMeasurable := hJ.comp testInput
    have integrated := testMeasurable.lintegral_prod_right'
      (ν := (volume : Measure K).toSphere)
    have same :
        (fun p : P × (CollisionNormal d × ℝ) =>
          ∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(p.2.1 : Velocity d)})ᗮ) 1,
            J (p.1, (p.2.1, p.2.2, heightChart p.2.1 p.2.2 theta))
            ∂((volume : Measure (Submodule.span ℝ {(p.2.1 : Velocity d)})ᗮ).toSphere)) =
        (fun p : P × (CollisionNormal d × ℝ) => ∫⁻ theta : S,
          J (p.1, (p.2.1, p.2.2, heightChart p.2.1 p.2.2
            (perpendicularSphereReflection omega0 p.2.1 theta)))
          ∂((volume : Measure K).toSphere)) := by
      funext p
      exact MeasurePreserving.lintegral_map_equiv
        (fun theta : Metric.sphere
            (0 : (Submodule.span ℝ {(p.2.1 : Velocity d)})ᗮ) 1 =>
          J (p.1, (p.2.1, p.2.2, heightChart p.2.1 p.2.2 theta)))
        (perpendicularSphereReflection omega0 p.2.1)
        (measurePreserving_perpendicularSphereReflection omega0 p.2.1)
    rw [same]
    exact integrated
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    letI : IsEmpty (CollisionNormal 0) := ⟨fun omega => by
      have zeroVector : (omega : Velocity 0) = 0 := Subsingleton.elim _ _
      exact zero_ne_one (by
        simpa only [zeroVector, norm_zero] using CollisionNormal.norm_coe omega)⟩
    exact measurable_of_empty _

end

end Boltzmann.HardSphere.NativePerpendicularSphereProfile
