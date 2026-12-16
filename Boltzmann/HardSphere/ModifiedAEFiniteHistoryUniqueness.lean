module

public import Boltzmann.HardSphere.CertifiedFiniteHistoryUniqueness
public import Boltzmann.HardSphere.ModifiedDynamicsAERealization

/-!
# Guarded selection independence derived from actual finite histories

Locked source: arXiv:2408.07818v3, Definition 3.15, Remark 3.16,
Proposition 4.5(1) and Appendix A, printed pages 29--30, 35 and
186--188. Both selections certify the SAME governing property.
The finite-history uniqueness argument is proved, not supplied as
ModifiedDynamicsWellDefinedAE or another trajectory-uniqueness premise.

At a fixed query only both selected histories through that query
must be finite. With genuine finiteness on every selected horizon,
ONE initial AE set works before ALL queries and arbitrary fallback
choices. This is obtained on the complement of the two supplied
exceptional sets, never by commuting an uncountable AE quantifier.

No certificate is demanded on either exceptional set. Arbitrary
fallbacks are not certified or asserted to preserve null images.
The results compare selections, not all possible infinite-history
certificates, and do not prove existence, measurability, a semigroup
law, source-converse completeness or any integral assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open MeasureTheory
open scoped NNReal

noncomputable section

/-- At a FIXED query, actual finite histories force the two selected raw
maps to agree AE; no pre-existing uniqueness hypothesis is used. -/
theorem ae_eq_of_finiteCollisions
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (first second : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (firstFinite : ∀ initial (outside : initial ∉ first.exceptional),
      (collisionTimesUpTo epsilon (first.certificate initial outside).trajectory query).Finite)
    (secondFinite : ∀ initial (outside : initial ∉ second.exceptional),
      (collisionTimesUpTo epsilon (second.certificate initial outside).trajectory query).Finite) :
    first.flowMap query =ᵐ[volume] second.flowMap query := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp first.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp second.exceptional_null] with initial outsideFirst outsideSecond
  have history := (first.certificate initial outsideFirst).prefixEquivalent_of_finiteCollisions
    (second.certificate initial outsideSecond) rfl query
    (firstFinite initial outsideFirst) (secondFinite initial outsideSecond)
  change first.flowMapWithFallback (fun _ state => state) query initial =
    second.flowMapWithFallback (fun _ state => state) query initial
  rw [first.flowMapWithFallback_apply_of_not_mem _ query initial outsideFirst,
    second.flowMapWithFallback_apply_of_not_mem _ query initial outsideSecond]
  exact (trajectoryPrefixEquivalent_iff.mp history) query le_rfl

/-- Finiteness on all selected horizons gives ONE good initial set before
ALL queries and ALL fallback choices. No uncountable AE intersection or
uniqueness assertion for infinite-history certificates is required. -/
theorem ae_allQueries_allFallbacks_eq_of_finiteCollisions
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (first second : ModifiedDynamicsAERealization epsilon Pro)
    (firstFinite : ∀ initial (outside : initial ∉ first.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (first.certificate initial outside).trajectory query).Finite)
    (secondFinite : ∀ initial (outside : initial ∉ second.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (second.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (firstFallback secondFallback : ℝ≥0 → Configuration d N → Configuration d N)
        (query : ℝ≥0),
        first.flowMapWithFallback firstFallback query initial =
          second.flowMapWithFallback secondFallback query initial := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp first.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp second.exceptional_null] with initial outsideFirst outsideSecond
  intro firstFallback secondFallback query
  have history := (first.certificate initial outsideFirst).prefixEquivalent_of_finiteCollisions
    (second.certificate initial outsideSecond) rfl query
    (firstFinite initial outsideFirst query) (secondFinite initial outsideSecond query)
  rw [first.flowMapWithFallback_apply_of_not_mem firstFallback query initial outsideFirst,
    second.flowMapWithFallback_apply_of_not_mem secondFallback query initial outsideSecond]
  exact (trajectoryPrefixEquivalent_iff.mp history) query le_rfl

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization
