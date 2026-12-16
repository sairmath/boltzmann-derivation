module

public import Boltzmann.HardSphere.AlexanderGlobalConstruction
public import Boltzmann.HardSphere.Section15FiniteAECanonicalSelection

/-!
# The existing actual dynamics discharge finite canonical-selection existence

The proved Alexander/BFK construction already gives an actual certificate
and its global finite collision bound for every governing property on one
ordinary conull initial set. Forget only the extra contact regularity and
restrict the SAME global bound to each closed horizon. This supplies the
previous finite selector's input without a new existence hypothesis.

The canonical selector keeps its literal joint-failure exceptional set,
so a concrete finite certificate still proves its own point is good even
when that point lies in a larger construction exceptional set. This does
not identify any distinct governing properties or total legacy oracle.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory
open scoped NNReal
noncomputable section

/-- The already constructed certificate has finite collisions on EVERY
bounded horizon, on one ordinary conull set for the queried governing rule. -/
theorem ae_exists_finite_modifiedDynamicsCertificate
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
        ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite := by
  filter_upwards [ae_exists_modifiedDynamicsCertificate_nongrazing dimension positive Pro]
    with initial existence
  obtain ⟨certificate, _nongrazing, bound⟩ := existence
  exact ⟨certificate, fun horizon => (bound.regularTrajectoryOn horizon).collisionTimesFinite⟩

/-- The existing canonical finite selector, now with its actual existence
input discharged by the established dynamics construction. -/
def alexanderFiniteCanonicalSelection
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) :
    ModifiedDynamicsAERealization epsilon Pro :=
  section15FiniteAECanonicalSelection
    (ae_exists_finite_modifiedDynamicsCertificate dimension positive Pro)

/-- The certificate actually selected by this concrete realization carries
its own all-horizon finiteness witness. No independent finite input remains. -/
theorem alexanderFiniteCanonicalSelection_finite
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) (initial : Configuration d N)
    (outside : initial ∉ (alexanderFiniteCanonicalSelection dimension positive Pro).exceptional)
    (query : ℝ≥0) :
    (collisionTimesUpTo epsilon
      ((alexanderFiniteCanonicalSelection dimension positive Pro).certificate initial outside).trajectory
      query).Finite :=
  section15FiniteAECanonicalSelection_finite
    (ae_exists_finite_modifiedDynamicsCertificate dimension positive Pro) initial outside query

end
end Boltzmann.HardSphere
