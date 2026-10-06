module

public import Boltzmann.HardSphere.AlexanderFiniteCanonicalSelection
public import Boltzmann.HardSphere.AlexanderWellDefinedness

/-!
# The finite selector is the established Alexander dynamics on its good set

The old actual regular-domain realization supplies a concrete certificate
and its proved all-horizon finite bound at every original Alexander-good
point. This proves that point is good for the smaller literal-failure set
of the finite selector. Existing uniqueness identifies their full trajectories.
One original initial conull set works before ALL governing properties,
query times and arbitrary raw exceptional fallbacks.

This is an agreement theorem for the existing physical dynamics. It does
not certify exceptional fallbacks or infer pointwise good-set membership
from an almost-everywhere statement. No new existence or regularity input
is introduced, and no measurability of arbitrary governing rules is claimed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory
open scoped NNReal
noncomputable section

/-- The original Alexander-good initial domain is contained in the finite
selector's good domain, and the SAME whole selected trajectories coincide. -/
theorem alexanderFiniteCanonicalSelection_agrees_of_notMem
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) (initial : Configuration d N)
    (good : initial ∉ alexanderDynamicalExceptionalSet d N epsilon) :
    ∃ outside : initial ∉ (alexanderFiniteCanonicalSelection dimension positive Pro).exceptional,
      ((alexanderFiniteCanonicalSelection dimension positive Pro).certificate initial outside).trajectory =
        (alexanderModifiedDynamicsRegularRealization dimension positive Pro).trajectory initial := by
  let original := alexanderModifiedDynamicsRegularRealization dimension positive Pro
  let selection := alexanderFiniteCanonicalSelection dimension positive Pro
  let certificate := original.certificate initial good
  have finite (query : ℝ≥0) :
      (collisionTimesUpTo epsilon certificate.trajectory query).Finite :=
    (certificate.regularTrajectoryOn_of_notMem_exceptional good query).collisionTimesFinite
  have outside : initial ∉ selection.exceptional :=
    (section15FiniteAECanonicalSelection_not_mem_iff
      (ae_exists_finite_modifiedDynamicsCertificate dimension positive Pro) initial).mpr
        ⟨certificate, finite⟩
  refine ⟨outside, ?_⟩
  have unique := original.trajectory_unique initial good (selection.certificate initial outside)
  exact unique.trans (original.extendTrajectory_eq_certificate (fun state _ => state) good).symm

/-- ONE original initial conull set precedes all rules, queries and raw
fallbacks. Thus the finite selector can consume established flow results. -/
theorem ae_alexanderFiniteCanonicalSelection_allGoverning_allTimes_allFallbacks
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (Pro : ModifiedGoverningProperty d N epsilon)
        (fallback : ℝ≥0 → Configuration d N → Configuration d N) (query : ℝ≥0),
        (alexanderFiniteCanonicalSelection dimension positive Pro).flowMapWithFallback
            fallback query initial =
          (alexanderModifiedDynamicsRegularRealization dimension positive Pro).flowMap query initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) positive)] with initial good
  intro Pro fallback query
  obtain ⟨outside, trajectories⟩ :=
    alexanderFiniteCanonicalSelection_agrees_of_notMem dimension positive Pro initial good
  rw [(alexanderFiniteCanonicalSelection dimension positive Pro).flowMapWithFallback_apply_of_not_mem
    fallback query initial outside, trajectories]
  rfl

end
end Boltzmann.HardSphere
