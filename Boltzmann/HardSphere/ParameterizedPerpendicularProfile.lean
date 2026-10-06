module

public import Boltzmann.HardSphere.NativePerpendicularProfile

/-!
# Passive parameters in the actual native perpendicular profile



Locked arXiv:2408.07818v3, Proposition 9.3(2), printed page 80,
(9.31)--(9.33). The original whole test may depend jointly on arbitrary
passive measurable parameters, the contact normal, partner velocity and
output velocity. Its intrinsic perpendicular integral is jointly
measurable in those passive parameters, the normal and the output.

Each actual native fiber is rewritten, with coefficient one and the
SAME test, using the proved measure-preserving reflection from one fixed
reference fiber. No measurable-family, finite-profile, source-law or
conditional-measure premise is added. Dimension zero is handled by its
empty normal domain, without choosing a nonexistent reference normal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ParameterizedPerpendicularProfile

open MeasureTheory NativePerpendicularProfile MeasurableNormalReflection
open scoped ENNReal

noncomputable section

/-- Joint measurability of the actual native perpendicular integral,
retaining arbitrary passive parameters and possibly infinite test values. -/
theorem measurable_parameterized_nativePerpendicularProfile
    {P : Type*} [MeasurableSpace P] {d : ℕ}
    {J : P × (CollisionNormal d × Velocity d × Velocity d) → ℝ≥0∞}
    (hJ : Measurable J) :
    Measurable (fun p : P × (CollisionNormal d × Velocity d) =>
      nativePerpendicularProfile (fun coordinates => J (p.1, coordinates)) p.2.1 p.2.2) := by
  classical
  by_cases hd : 0 < d
  · let omega0 : CollisionNormal d := referenceNormal hd
    let K : Submodule ℝ (Velocity d) :=
      (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
    have reflectionInput : Measurable
        (fun p : (P × (CollisionNormal d × Velocity d)) × K =>
          (p.1.2.1, p.2)) := by
      fun_prop
    have reflected := (measurable_perpendicularReflection omega0).comp reflectionInput
    have testInput : Measurable
        (fun p : (P × (CollisionNormal d × Velocity d)) × K =>
          (p.1.1, (p.1.2.1, p.1.2.2 +
            (perpendicularReflection omega0 p.1.2.1 p.2 : Velocity d), p.1.2.2))) :=
      measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk
          ((measurable_fst.snd.snd.add reflected).prodMk measurable_fst.snd.snd))
    have testMeasurable := hJ.comp testInput
    have integrated := testMeasurable.lintegral_prod_right'
      (ν := (volume : Measure K))
    have same :
        (fun p : P × (CollisionNormal d × Velocity d) =>
          nativePerpendicularProfile (fun coordinates => J (p.1, coordinates))
            p.2.1 p.2.2) =
        (fun p : P × (CollisionNormal d × Velocity d) => ∫⁻ w : K,
          J (p.1, (p.2.1,
            p.2.2 + (perpendicularReflection omega0 p.2.1 w : Velocity d), p.2.2))) := by
      funext p
      exact nativePerpendicularProfile_eq_reference
        (fun coordinates => J (p.1, coordinates)) omega0 p.2.1 p.2.2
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

end Boltzmann.HardSphere.ParameterizedPerpendicularProfile
