module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Native scalar and perpendicular coordinates at an actual unit normal



Locked arXiv:2408.07818v3, Proposition 9.3(2), the passage from (9.31)
to (9.32), printed page 80. The perpendicular carrier is the intrinsic
orthogonal-complement subspace, with its native Euclidean volume; it is
not ambient velocity volume restricted to a hyperplane.

The unit-span isometry, orthogonal decomposition, native WithLp product
volume and translation give a genuine coefficient-one measurable chart.
The final lower-integral identity preserves a measurable joint test of
the original velocity and both recovered coordinates. No frame choice,
measurable normal-family hypothesis, positive-dimension assumption or
collision-source/coarea identity is supplied or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Native normal and perpendicular coordinates, translated by the fixed
relative-velocity center. An actual unit normal supplies the unit-span map. -/
def normalPerpendicularChart {d : ℕ} (v : Velocity d) (omega : CollisionNormal d) :
    (ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) ≃ᵐ Velocity d :=
  let L : Submodule ℝ (Velocity d) := Submodule.span ℝ {(omega : Velocity d)}
  let unitSpan : ℝ ≃ₗᵢ[ℝ] L :=
    LinearIsometryEquiv.toSpanUnitSingleton (omega : Velocity d)
      (CollisionNormal.norm_coe omega)
  ((((unitSpan.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ↥Lᗮ)).trans
    (MeasurableEquiv.toLp 2 (L × Lᗮ))).trans
      L.orthogonalDecomposition.symm.toMeasurableEquiv).trans
        (MeasurableEquiv.addLeft v))

/-- The chart is the literal scalar/perpendicular sum in the paper. -/
theorem normalPerpendicularChart_apply {d : ℕ} (v : Velocity d)
    (omega : CollisionNormal d)
    (p : ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) :
    normalPerpendicularChart v omega p =
      v + p.1 • (omega : Velocity d) + (p.2 : Velocity d) := by
  change v + (p.1 • (omega : Velocity d) + (p.2 : Velocity d)) = _
  rw [add_assoc]

/-- The recovered scalar is exactly the original relative normal coordinate. -/
theorem normalPerpendicularChart_symm_fst {d : ℕ} (v : Velocity d)
    (omega : CollisionNormal d) (u : Velocity d) :
    ((normalPerpendicularChart v omega).symm u).1 =
      inner ℝ (u - v) (omega : Velocity d) := by
  have scalar (p : ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) :
      inner ℝ (normalPerpendicularChart v omega p - v) (omega : Velocity d) = p.1 := by
    have orthogonal : inner ℝ (p.2 : Velocity d) (omega : Velocity d) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2.property
    rw [normalPerpendicularChart_apply]
    have difference : v + p.1 • (omega : Velocity d) + (p.2 : Velocity d) - v =
        p.1 • (omega : Velocity d) + (p.2 : Velocity d) := by abel
    rw [difference, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      CollisionNormal.norm_coe, one_pow, mul_one, orthogonal, add_zero]
  have recovered := scalar ((normalPerpendicularChart v omega).symm u)
  rw [(normalPerpendicularChart v omega).apply_symm_apply] at recovered
  exact recovered.symm

/-- The chart preserves the native real-times-perpendicular product volume
with coefficient one, including the intrinsic zero-dimensional case. -/
theorem measurePreserving_normalPerpendicularChart {d : ℕ} (v : Velocity d)
    (omega : CollisionNormal d) :
    MeasurePreserving (normalPerpendicularChart v omega)
      ((volume : Measure ℝ).prod
        (volume : Measure ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)))
      (volume : Measure (Velocity d)) := by
  let L : Submodule ℝ (Velocity d) := Submodule.span ℝ {(omega : Velocity d)}
  let unitSpan : ℝ ≃ₗᵢ[ℝ] L :=
    LinearIsometryEquiv.toSpanUnitSingleton (omega : Velocity d)
      (CollisionNormal.norm_coe omega)
  have product : MeasurePreserving
      (fun p : ℝ × ↥Lᗮ => (unitSpan p.1, p.2))
      ((volume : Measure ℝ).prod (volume : Measure ↥Lᗮ))
      ((volume : Measure L).prod (volume : Measure ↥Lᗮ)) :=
    unitSpan.measurePreserving.prod (MeasurePreserving.id _)
  have hilbert := (WithLp.volume_preserving_toLp L ↥Lᗮ).comp product
  have decomposition := L.orthogonalDecomposition.symm.measurePreserving.comp hilbert
  exact (measurePreserving_add_left (volume : Measure (Velocity d)) v).comp decomposition

/-- Literal normal/perpendicular disintegration of the SAME joint test.
No measurability of an existential event or conditional source is assumed. -/
theorem lintegral_same_joint_test {d : ℕ} (v : Velocity d)
    (omega : CollisionNormal d)
    {H : Velocity d × (ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ u : Velocity d, H (u, (normalPerpendicularChart v omega).symm u) =
      ∫⁻ r : ℝ, ∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
        H (v + r • (omega : Velocity d) + (w : Velocity d), (r, w)) := by
  have originalMeasurable : Measurable
      (fun u : Velocity d => H (u, (normalPerpendicularChart v omega).symm u)) :=
    hH.comp (measurable_id.prodMk (normalPerpendicularChart v omega).symm.measurable)
  have coordinateMeasurable : Measurable
      (fun p : ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ) =>
        H (normalPerpendicularChart v omega p, p)) :=
    hH.comp ((normalPerpendicularChart v omega).measurable.prodMk measurable_id)
  calc
    _ = ∫⁻ p : ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
        H (normalPerpendicularChart v omega p,
          (normalPerpendicularChart v omega).symm (normalPerpendicularChart v omega p))
        ∂((volume : Measure ℝ).prod
          (volume : Measure ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ))) :=
      ((measurePreserving_normalPerpendicularChart v omega).lintegral_comp
        originalMeasurable).symm
    _ = ∫⁻ p : ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
        H (normalPerpendicularChart v omega p, p)
        ∂((volume : Measure ℝ).prod
          (volume : Measure ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ))) := by
      simp only [MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ r : ℝ, ∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
        H (normalPerpendicularChart v omega (r, w), (r, w)) :=
      lintegral_prod _ coordinateMeasurable.aemeasurable
    _ = _ := by simp only [normalPerpendicularChart_apply]

end

end Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates
