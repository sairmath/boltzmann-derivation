module

public import Boltzmann.HardSphere.Section15FiniteAESelection
public import Boltzmann.HardSphere.CertifiedFiniteHistoryUniqueness

/-!
# Finite AE selection with its exact failure set exposed

Source: arXiv:2408.07818v3, Definition 3.15, Remark 3.16 and Appendix A.
The independent input is ordinary AE existence of a certificate with
finite collisions on every bounded horizon. It is NOT derived here.
The SAME certificate and its finiteness witness are selected jointly.

The exceptional set is exactly failure of this joint existence property.
Thus a concrete finite certificate proves its own initial state is good,
without applying an AE assertion to that arbitrary initial state. Actual
finite-history uniqueness then identifies the selected whole trajectory
with every supplied finite certificate on that same initial carrier.
No total legacy realization, measurability or indicator is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical MeasureTheory Set
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}

/-- Canonical finite selection. The AE input proves only that the literal
failure set is null; pointwise membership has its own exact witness. -/
def section15FiniteAECanonicalSelection
    (input : ∀ᵐ initial : Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
        ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite) :
    ModifiedDynamicsAERealization epsilon Pro where
  exceptional := {initial | ¬ ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
    ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite}
  exceptional_null := measure_eq_zero_iff_ae_notMem.mpr (by
    simpa only [Set.mem_ofPred_eq, not_not] using input)
  certificate initial outside := (not_not.mp outside).choose

variable (input : ∀ᵐ initial : Configuration d N ∂volume,
  ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
    ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite)

/-- Exact pointwise good-set membership, not an AE specialization. -/
theorem section15FiniteAECanonicalSelection_not_mem_iff (initial : Configuration d N) :
    initial ∉ (section15FiniteAECanonicalSelection input).exceptional ↔
      ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
        ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite := by
  change (¬ ¬ ∃ certificate : ModifiedDynamicsCertificate epsilon Pro initial,
    ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite) ↔ _
  exact not_not

/-- Finiteness belongs to the certificate that was actually selected. -/
theorem section15FiniteAECanonicalSelection_finite
    (initial : Configuration d N)
    (outside : initial ∉ (section15FiniteAECanonicalSelection input).exceptional)
    (query : ℝ≥0) :
    (collisionTimesUpTo epsilon
      ((section15FiniteAECanonicalSelection input).certificate initial outside).trajectory query).Finite :=
  (not_not.mp outside).choose_spec query

/-- Whole-trajectory equality uses genuine finiteness of BOTH certificates
at every query, never an assertion about arbitrary infinite histories. -/
theorem section15FiniteAECanonicalSelection_trajectory_eq
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (finite : ∀ query : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory query).Finite)
    (outside : initial ∉ (section15FiniteAECanonicalSelection input).exceptional) :
    ((section15FiniteAECanonicalSelection input).certificate initial outside).trajectory =
      certificate.trajectory := by
  funext query
  have agrees := ((section15FiniteAECanonicalSelection input).certificate initial outside).prefixEquivalent_of_finiteCollisions
      certificate rfl query
      (section15FiniteAECanonicalSelection_finite input initial outside query) (finite query)
  exact (trajectoryPrefixEquivalent_iff.mp agrees) query le_rfl

end
end Boltzmann.HardSphere
