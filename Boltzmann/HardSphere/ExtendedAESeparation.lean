module

public import Boltzmann.HardSphere.ExtendedSeparationRegularity
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Conditional E separation on the genuine common AE certificate domain

Locked source: arXiv:2408.07818v3, Remark 3.16, Remark 4.2 and the
complete Proposition 4.5 proof in Appendix A, printed pages 30, 35 and
186--188. The worker's actual-certificate separation proof is applied to
the corrected common-domain Alexander input, not to a total certified
realization. No certificate is demanded at exceptional initial data.

Matching contacts along the SAME selected good-domain trajectories remain
an explicit supplementary premise. No implication from collision finiteness
or ordinary Alexander regularity is asserted. One initial null set is removed
before all particles and all pairs of times. The original non-strict distance,
incoming event values and non-strict D_N are unchanged.

The arbitrary raw fallback need not be physical; its actual identity choice
is irrelevant off the common null set. No new realization, regularity input,
flow measurability, E/O identity or unconditional Remark 4.2 is constructed.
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

/-- The SAME geometric supplement on the corrected common good domain.
It says nothing about selected or certified values on the exceptional set. -/
def ExtendedContactRegularity
    (input : Proposition45AlexanderAERegularityInput reading context) : Prop :=
  ∀ initial (outside : initial ∉ input.exceptional) (time : ℝ≥0),
    ActiveContactsFormMatching epsilon
      ((input.extendedCertificate initial outside).trajectory time)

/-- Actual certificate separation on every good initial state, without
requiring any total certified realization as an input. -/
theorem extended_separationPreserved_off_exceptional
    (input : Proposition45AlexanderAERegularityInput reading context)
    (contacts : input.ExtendedContactRegularity)
    (initial : Configuration d N) (outside : initial ∉ input.exceptional) :
    ExtendedSeparationPreserved (input.extendedCertificate initial outside) :=
  ExtendedDynamicsCertificate.separationPreserved_of_regular
    (input.extendedCertificate initial outside)
    (input.extended_finiteCollisions_off_exceptional initial outside)
    (contacts initial outside)

/-- The original D_N is preserved along the SAME good-domain certificate. -/
theorem extended_nonoverlap_off_exceptional
    (input : Proposition45AlexanderAERegularityInput reading context)
    (contacts : input.ExtendedContactRegularity)
    (initial : Configuration d N) (outside : initial ∉ input.exceptional)
    (nonoverlap : Boltzmann.Nonoverlap epsilon initial) (time : ℝ≥0) :
    Boltzmann.Nonoverlap epsilon
      ((input.extendedCertificate initial outside).trajectory time) :=
  ExtendedDynamicsCertificate.nonoverlap_of_regular
    (input.extendedCertificate initial outside)
    (input.extended_finiteCollisions_off_exceptional initial outside)
    (contacts initial outside) nonoverlap time

/-- One initial AE set supports the actual raw-map separation statement
for ALL labels and ALL starting/query times, and D_N invariance together. -/
theorem ae_extendedAEFlowMap_separation_and_nonoverlap
    (input : Proposition45AlexanderAERegularityInput reading context)
    (contacts : input.ExtendedContactRegularity) :
    ∀ᵐ initial : Configuration d N ∂volume,
      (∀ first second : Fin N, first ≠ second → ∀ start time : ℝ≥0, start ≤ time →
        epsilon ≤ dist
          (Boltzmann.position (input.extendedAERealization.flowMap start initial first))
          (Boltzmann.position (input.extendedAERealization.flowMap start initial second)) →
        epsilon ≤ dist
          (Boltzmann.position (input.extendedAERealization.flowMap time initial first))
          (Boltzmann.position (input.extendedAERealization.flowMap time initial second))) ∧
      (Boltzmann.Nonoverlap epsilon initial → ∀ time : ℝ≥0,
        Boltzmann.Nonoverlap epsilon (input.extendedAERealization.flowMap time initial)) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial outside
  have selected (time : ℝ≥0) : input.extendedAERealization.flowMap time initial =
      (input.extendedCertificate initial outside).trajectory time :=
    input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  constructor
  · intro first second different start time ordered separated
    rw [selected start] at separated
    rw [selected time]
    exact input.extended_separationPreserved_off_exceptional contacts initial outside
      first second different start time ordered separated
  · intro nonoverlap time
    rw [selected time]
    exact input.extended_nonoverlap_off_exceptional contacts initial outside nonoverlap time

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
