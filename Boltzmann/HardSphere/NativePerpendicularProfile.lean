module

public import Boltzmann.HardSphere.MeasurableNormalReflection
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The native varying-perpendicular profile



Locked source: arXiv:2408.07818v3, Proposition 9.3(2), printed page 80,
the intrinsic perpendicular integral in (9.32).

The profile retains the whole test, its normal, both velocity arguments,
and the intrinsic Euclidean volume on the perpendicular subspace. An
explicit measurable reflection rewrites each fiber over one fixed native
reference fiber, with coefficient one. Parameterized integration then
proves joint measurability without a measurable-family premise. Infinite
profile values are permitted; neither finite total mass nor a collision
source identity is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePerpendicularProfile

open MeasureTheory MeasurableNormalReflection
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The literal perpendicular integral uses native subspace volume, not
ambient volume restricted to a hyperplane. -/
def nativePerpendicularProfile
    (J : CollisionNormal d × Velocity d × Velocity d → ℝ≥0∞)
    (omega : CollisionNormal d) (y : Velocity d) : ℝ≥0∞ :=
  ∫⁻ w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ,
    J (omega, y + (w : Velocity d), y)

/-- Every fixed reference fiber gives the exact same lower integral, with
the same test and coefficient one. A measurable equivalence makes this
identity valid even before assuming measurability of the test. -/
theorem nativePerpendicularProfile_eq_reference
    (J : CollisionNormal d × Velocity d × Velocity d → ℝ≥0∞)
    (omega0 omega : CollisionNormal d) (y : Velocity d) :
    nativePerpendicularProfile J omega y =
      ∫⁻ w : (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ,
        J (omega, y + (perpendicularReflection omega0 omega w : Velocity d), y) := by
  unfold nativePerpendicularProfile
  exact MeasurePreserving.lintegral_map_equiv
    (fun w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ =>
      J (omega, y + (w : Velocity d), y))
    (perpendicularReflection omega0 omega).toMeasurableEquiv
    (measurePreserving_perpendicularReflection omega0 omega)

/-- Joint measurability of the actual native profile is derived from the
explicit reflected reference-fiber integral. Dimension zero has empty
normal domain and needs no artificial choice of a unit vector. -/
theorem measurable_nativePerpendicularProfile
    {J : CollisionNormal d × Velocity d × Velocity d → ℝ≥0∞}
    (hJ : Measurable J) :
    Measurable (fun p : CollisionNormal d × Velocity d =>
      nativePerpendicularProfile J p.1 p.2) := by
  classical
  by_cases hd : 0 < d
  · let omega0 : CollisionNormal d := referenceNormal hd
    let K : Submodule ℝ (Velocity d) :=
      (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
    have reflectionInput : Measurable
        (fun p : (CollisionNormal d × Velocity d) × K => (p.1.1, p.2)) := by
      fun_prop
    have reflected := (measurable_perpendicularReflection omega0).comp reflectionInput
    have testInput : Measurable
        (fun p : (CollisionNormal d × Velocity d) × K =>
          (p.1.1, p.1.2 +
            (perpendicularReflection omega0 p.1.1 p.2 : Velocity d), p.1.2)) :=
      measurable_fst.fst.prodMk
        ((measurable_fst.snd.add reflected).prodMk measurable_fst.snd)
    have testMeasurable := hJ.comp testInput
    have integrated := testMeasurable.lintegral_prod_right'
      (ν := (volume : Measure K))
    have same :
        (fun p : CollisionNormal d × Velocity d =>
          nativePerpendicularProfile J p.1 p.2) =
        (fun p : CollisionNormal d × Velocity d => ∫⁻ w : K,
          J (p.1, p.2 + (perpendicularReflection omega0 p.1 w : Velocity d), p.2)) := by
      funext p
      exact nativePerpendicularProfile_eq_reference J omega0 p.1 p.2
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

end Boltzmann.HardSphere.NativePerpendicularProfile
