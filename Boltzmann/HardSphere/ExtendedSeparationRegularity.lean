import Boltzmann.HardSphere.ExtendedSeparationFinite
import Boltzmann.HardSphere.Proposition45

/-!
# Remark 4.2 on the regular extended trajectories

The paper's convention on printed p. 5 removes exceptional initial states
also for modified dynamics. Remark 4.2 (p. 35) and Appendix A (p. 187)
are formalized here on that regular domain, retaining the non-strict
distance inequality and the original incoming event values.

The finite-interval argument is proved from the actual E certificate in
`ExtendedSeparationInterval` and `ExtendedSeparationFinite`. This module
passes to all horizons and then to one common full-measure initial set.

The external inputs are explicit. The existing Alexander input supplies
bounded-horizon finiteness on the same selected trajectories. Its geometric
singularity-avoidance companion below supplies absence of shared-particle
multiple contacts on the same exceptional-set complement. Alexander's
ordinary-flow singular set includes these contacts (Theorem II.B.1 and
II.B.2); the use for E-dynamics is the extension of that regularity argument
invoked in the paper's Appendix A. It is not claimed to follow from the
existing finite-count field alone, nor to be the verbatim scope of the
three-dimensional ordinary-flow theorem. No separation or E/T flow conclusion
is included among these external premises.
-/

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-- The original closed non-overlap domain is invariant on a regular finite
horizon, by applying pairwise separation to the actual initial state. -/
theorem ExtendedDynamicsCertificate.nonoverlap_on_finite_horizon
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {T t : ℝ≥0}
    (finite : (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (contacts : ∀ a : ℝ≥0, a ≤ T →
      ActiveContactsFormMatching epsilon (certificate.trajectory a))
    (initial : Boltzmann.Nonoverlap epsilon z0) (ht : t ≤ T) :
    Boltzmann.Nonoverlap epsilon (certificate.trajectory t) := by
  intro i j hij
  apply certificate.separated_on_finite_horizon (s := 0) finite contacts hij bot_le ht
  simpa only [certificate.initial] using initial i j hij

/-- Remark 4.2 for one actual E certificate regular on every bounded
horizon. All original labels and all starting and ending times are quantified
after the same trajectory regularity assumptions. -/
theorem ExtendedDynamicsCertificate.separationPreserved_of_regular
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (finite : ∀ T : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (contacts : ∀ a : ℝ≥0,
      ActiveContactsFormMatching epsilon (certificate.trajectory a)) :
    ExtendedSeparationPreserved certificate := by
  intro i j hij s t hst hsep
  exact certificate.separated_on_finite_horizon (finite t)
    (fun a _ => contacts a) hij hst le_rfl hsep

/-- The same regular E trajectory stays in the original non-strict `D_N`
at every later time whenever its actual initial configuration lies in `D_N`. -/
theorem ExtendedDynamicsCertificate.nonoverlap_of_regular
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (finite : ∀ T : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (contacts : ∀ a : ℝ≥0,
      ActiveContactsFormMatching epsilon (certificate.trajectory a))
    (initial : Boltzmann.Nonoverlap epsilon z0) (t : ℝ≥0) :
    Boltzmann.Nonoverlap epsilon (certificate.trajectory t) :=
  certificate.nonoverlap_on_finite_horizon (finite t)
    (fun a _ => contacts a) initial le_rfl

namespace Proposition45AlexanderRegularityInput

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}

/-- The geometric part of the E-version of Alexander singularity avoidance,
on the very same exceptional set and selected E trajectories as the existing
regularity input. It excludes shared-particle triple contacts, independently
of any radial sign. This is an explicit external premise, not a theorem
deduced from finite collision counts and not a separation assumption. -/
def ExtendedContactRegularity
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) : Prop :=
  ∀ z0, z0 ∉ input.exceptional → ∀ t : ℝ≥0,
    ActiveContactsFormMatching epsilon ((extended.certificate z0).trajectory t)

/-- The common regular set supports Remark 4.2 for every pair and every
time on the original selected certificate. -/
theorem extended_separationPreserved_off_exceptional
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (contacts : input.ExtendedContactRegularity)
    (z0 : Boltzmann.Configuration d N) (hz0 : z0 ∉ input.exceptional) :
    ExtendedSeparationPreserved (extended.certificate z0) :=
  ExtendedDynamicsCertificate.separationPreserved_of_regular (extended.certificate z0)
    (input.extended_finiteCollisions_off_exceptional z0 hz0)
    (contacts z0 hz0)

/-- One null exceptional set is removed before quantifying over all pairs
and all real times. No uncountable union of fixed-time exceptions is taken. -/
theorem extended_separationPreserved_ae
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (contacts : input.ExtendedContactRegularity) :
    ∀ᵐ z0, ExtendedSeparationPreserved (extended.certificate z0) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null] with z0 hz0
  exact input.extended_separationPreserved_off_exceptional contacts z0 hz0

/-- The original non-strict domain is preserved by every trajectory in the
same regular initial set, including all later collision-time values. -/
theorem extended_nonoverlap_off_exceptional
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (contacts : input.ExtendedContactRegularity)
    (z0 : Boltzmann.Configuration d N) (hz0 : z0 ∉ input.exceptional)
    (initial : Boltzmann.Nonoverlap epsilon z0) (t : ℝ≥0) :
    Boltzmann.Nonoverlap epsilon ((extended.certificate z0).trajectory t) :=
  ExtendedDynamicsCertificate.nonoverlap_of_regular (extended.certificate z0)
    (input.extended_finiteCollisions_off_exceptional z0 hz0)
    (contacts z0 hz0) initial t

/-- AE-selected preservation of `D_N`, with the initial membership premise
and all later times inside a single initial-state AE quantifier. -/
theorem extended_nonoverlap_ae
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (contacts : input.ExtendedContactRegularity) :
    ∀ᵐ z0, Boltzmann.Nonoverlap epsilon z0 → ∀ t : ℝ≥0,
      Boltzmann.Nonoverlap epsilon ((extended.certificate z0).trajectory t) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null] with z0 hz0
  exact input.extended_nonoverlap_off_exceptional contacts z0 hz0

/-- Both assertions of Remark 4.2 hold together outside the same one null
set. This asserts nothing about selected certificates on that exceptional set. -/
theorem extended_separation_and_nonoverlap_ae
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (contacts : input.ExtendedContactRegularity) :
    ∀ᵐ z0, ExtendedSeparationPreserved (extended.certificate z0) ∧
      (Boltzmann.Nonoverlap epsilon z0 → ∀ t : ℝ≥0,
        Boltzmann.Nonoverlap epsilon ((extended.certificate z0).trajectory t)) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null] with z0 hz0
  exact ⟨input.extended_separationPreserved_off_exceptional contacts z0 hz0,
    input.extended_nonoverlap_off_exceptional contacts z0 hz0⟩

end Proposition45AlexanderRegularityInput

end

end Boltzmann.HardSphere
