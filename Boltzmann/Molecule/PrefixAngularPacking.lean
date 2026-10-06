module

public import Boltzmann.Molecule.ActualFinitePrefixIntegral

/-!
# Pack the actual next angular integral into its plain-radius base measure

Consumer: the finite successor combines the literal velocity/time/radius/
normal output of C2079 with C2080's next-prefix parameter product. All
scalar Jacobians stay inside the integrand. This identity contributes no
normalization and applies to the empty-normal case without choosing a normal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PrefixAngularPacking

open MeasureTheory Set ActualFinitePrefixIntegral
open scoped ENNReal

noncomputable section

theorem lintegral_angularBaseMeasure (d : ℕ) (F : Angular d → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ value, F value ∂angularBaseMeasure d) =
      ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
        ∫⁻ normal : HardSphere.CollisionNormal d,
          F (velocity, time, radius, normal) ∂HardSphere.collisionSphereMeasure d
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  unfold angularBaseMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro velocity
  have hVelocity : Measurable (fun value => F (velocity, value)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hVelocity.aemeasurable]
  apply lintegral_congr
  intro time
  have hTime : Measurable (fun value => F (velocity, time, value)) :=
    hVelocity.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hTime.aemeasurable

end

end Boltzmann.Molecule.PrefixAngularPacking
