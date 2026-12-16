module

public import Boltzmann.HardSphere.AlexanderRegularRealization
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow

/-!
# Reuse a regular-domain realization through the existing AE interface

Forget only the uniqueness field. The exceptional set and every selected
certificate are unchanged, and both original raw maps use the same identity
fallback. The resulting flow equality is pointwise, including exceptional
inputs, so it can be used inside literal physical fibers without an
invalid replacement based only on almost-everywhere map equality.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsRegularRealization
open MeasureTheory
open scoped NNReal
noncomputable section

/-- The same exceptional domain and certificates in the smaller interface. -/
def asAERealization {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (regular : ModifiedDynamicsRegularRealization epsilon Pro) :
    ModifiedDynamicsAERealization epsilon Pro where
  exceptional := regular.exceptional
  exceptional_null := regular.exceptional_null
  certificate := regular.certificate

/-- Exact original identity-fallback flow equality on EVERY initial input. -/
theorem asAERealization_flowMap {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (regular : ModifiedDynamicsRegularRealization epsilon Pro)
    (query : ℝ≥0) (initial : Configuration d N) :
    regular.asAERealization.flowMap query initial = regular.flowMap query initial := by
  classical
  by_cases bad : initial ∈ regular.exceptional
  · have notOutside : ¬ initial ∉ regular.exceptional := not_not.mpr bad
    change (if outside : initial ∉ regular.exceptional then
      (regular.certificate initial outside).trajectory query else initial) =
      regular.extendTrajectory (fun state _ => state) initial query
    simp only [dite_eq_right notOutside, extendTrajectory, dite_eq_left bad]
  · change (if outside : initial ∉ regular.exceptional then
      (regular.certificate initial outside).trajectory query else initial) =
      regular.extendTrajectory (fun state _ => state) initial query
    rw [dite_eq_left bad, regular.extendTrajectory_eq_certificate _ bad]

end
end Boltzmann.HardSphere.ModifiedDynamicsRegularRealization
