module

public import Boltzmann.HardSphere.ExtendedStrictInitialSeparation
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# Original closed D_N preservation on one genuine E initial AE domain

Locked source: arXiv:2408.07818v3, Definition 1.1, the exception convention
on printed page 5, Remark 4.2, Proposition 4.5 and its COMPLETE Appendix A
proof, printed pages 3--5, 35 and 186--188. The domain in the conclusions
is the original NON-STRICT pairwise non-overlap domain.

The original contact-boundary nullity is removed together with the genuine
guarded Alexander input's one exceptional set. Only on that common initial
set does original non-overlap imply strict initial separation. The proved
finite-horizon E argument then gives every later incoming state in D_N.
Actual well-definedness transfers selected finite collision histories to
ALL certificates of the SAME E rule; no competitor's finiteness is assumed.

The one AE quantifier precedes all certificates, all times and, for raw
totalizations, all fallback choices. The fixed-time collision-null fields
are unused. No ExtendedContactRegularity supplement, uncountable exceptional
union, pointwise replacement of D_N, arbitrary-start separation statement,
ordinary-flow identity, flow measurability or BFK bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- Original D_N is preserved by EVERY genuine E certificate on ONE
initial full-volume set, before all query times. Initial strict separation
and each certificate's finite histories are derived, not extra inputs. -/
theorem ae_allExtendedCertificates_nonoverlap
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      Nonoverlap epsilon initial →
        ∀ (certificate : ExtendedDynamicsCertificate epsilon initial) (time : ℝ≥0),
          Nonoverlap epsilon (certificate.trajectory time) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    ae_initialConfiguration_noContact (d := d) (N := N) context.epsilon_pos]
    with initial outside noContact
  intro nonoverlap certificate time
  have strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position (initial i)) (position (initial j)) := by
    intro i j different
    exact lt_of_le_of_ne (nonoverlap i j different) (noContact i j).symm
  obtain ⟨reference, unique⟩ := input.extended_wellDefined_off_exceptional initial outside
  have same : certificate.trajectory =
      (input.extendedCertificate initial outside).trajectory :=
    (unique certificate).trans (unique (input.extendedCertificate initial outside)).symm
  have finite : ∀ horizon : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite := by
    intro horizon
    rw [same]
    exact input.extended_finiteCollisions_off_exceptional initial outside horizon
  exact certificate.nonoverlap_of_strict_initial finite strictInitial time

/-- The SAME guarded E raw map preserves the original closed domain for
all times and all fallback choices on one initial AE set. The standard
`flowMap` is the identity-fallback specialization. Bad-state fallbacks
are not certified or constrained. -/
theorem ae_allFallbacks_extendedAEFlowMap_nonoverlap
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      Nonoverlap epsilon initial →
        ∀ (fallback : ℝ≥0 → Configuration d N → Configuration d N) (time : ℝ≥0),
          Nonoverlap epsilon
            (input.extendedAERealization.flowMapWithFallback fallback time initial) := by
  filter_upwards [input.ae_allExtendedCertificates_nonoverlap,
    measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial invariant outside
  intro nonoverlap fallback time
  rw [input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
    fallback time initial outside]
  exact invariant nonoverlap (input.extendedCertificate initial outside) time

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
