module

public import Boltzmann.HardSphere.Proposition45

/-!
# Proposition 4.5 Alexander input with certificates only almost everywhere

Locked source: arXiv:2408.07818v3, Remark 3.16, Proposition 4.5(1)
and its complete Appendix A proof, printed pages 30, 35 and 186--188.
The source's exceptional-set formulation does not require a certified
trajectory at every initial configuration. This NEW input therefore
selects E- and T-certificates only outside one common null set, retaining
the original well-definedness targets and finite-horizon collision laws.

Fixed-time collision nullity retains its separate `forall time` quantifier.
The collision set explicitly quantifies an outside-exceptional proof;
there is no certificate or certified fallback on the exceptional set.

The existing total-realization input is unchanged. Its one-way conversion
below merely restricts its selected certificates to the common good set.
No converse, inhabitance, new Alexander theorem, trajectory measurability,
integral law or global trajectory-existence claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-- Source-compatible Alexander data on a common full-volume domain.
Unlike the original input, this structure has no total-realization
parameter and requires no certificate on its exceptional set. -/
structure Proposition45AlexanderAERegularityInput
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma) where
  exceptional : Set (Configuration d N)
  exceptional_null : volume exceptional = 0
  extendedCertificate : ∀ initial : Configuration d N, initial ∉ exceptional →
    ExtendedDynamicsCertificate epsilon initial
  truncatedCertificate : ∀ initial : Configuration d N, initial ∉ exceptional →
    Definition43TruncatedDynamicsCertificate reading context initial
  extended_wellDefined_off_exceptional :
    ∀ initial, initial ∉ exceptional → ExtendedDynamicsWellDefinedAt epsilon initial
  truncated_wellDefined_off_exceptional :
    ∀ initial, initial ∉ exceptional →
      Definition43TruncatedDynamicsWellDefinedAt reading context initial
  extended_finiteCollisions_off_exceptional :
    ∀ initial (outside : initial ∉ exceptional) (horizon : ℝ≥0),
      (collisionTimesUpTo epsilon
        (extendedCertificate initial outside).trajectory horizon).Finite
  truncated_finiteCollisions_off_exceptional :
    ∀ initial (outside : initial ∉ exceptional) (horizon : ℝ≥0),
      (collisionTimesUpTo epsilon
        (truncatedCertificate initial outside).trajectory horizon).Finite
  extended_fixedTimeCollision_null : ∀ time : ℝ≥0,
    volume {initial : Configuration d N |
      ∃ outside : initial ∉ exceptional,
        CollisionAt epsilon (extendedCertificate initial outside).trajectory time} = 0
  truncated_fixedTimeCollision_null : ∀ time : ℝ≥0,
    volume {initial : Configuration d N |
      ∃ outside : initial ∉ exceptional,
        CollisionAt epsilon (truncatedCertificate initial outside).trajectory time} = 0

/-- The guarded input yields the SAME original Proposition 4.5(1) target,
including existence and trajectory uniqueness almost everywhere. -/
theorem Proposition45AlexanderAERegularityInput.part1
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    Proposition45Part1Claim reading context := by
  constructor
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
      with initial outside
    exact input.extended_wellDefined_off_exceptional initial outside
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
      with initial outside
    exact input.truncated_wellDefined_off_exceptional initial outside

/-- A supplied old total-realization input restricts to the guarded input.
The guarded fixed-time collision set is a subset of the old selected set;
this direction does not construct total certificates from AE data. -/
def Proposition45AlexanderRegularityInput.toAERegularityInput
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    Proposition45AlexanderAERegularityInput reading context where
  exceptional := input.exceptional
  exceptional_null := input.exceptional_null
  extendedCertificate := fun initial _outside => extended.certificate initial
  truncatedCertificate := fun initial _outside => truncated.certificate initial
  extended_wellDefined_off_exceptional := input.extended_wellDefined_off_exceptional
  truncated_wellDefined_off_exceptional := input.truncated_wellDefined_off_exceptional
  extended_finiteCollisions_off_exceptional :=
    input.extended_finiteCollisions_off_exceptional
  truncated_finiteCollisions_off_exceptional :=
    input.truncated_finiteCollisions_off_exceptional
  extended_fixedTimeCollision_null := by
    intro time
    refine measure_mono_null ?_ (input.extended_fixedTimeCollision_null time)
    rintro initial ⟨_outside, collision⟩
    exact collision
  truncated_fixedTimeCollision_null := by
    intro time
    refine measure_mono_null ?_ (input.truncated_fixedTimeCollision_null time)
    rintro initial ⟨_outside, collision⟩
    exact collision

end

end Boltzmann.HardSphere
