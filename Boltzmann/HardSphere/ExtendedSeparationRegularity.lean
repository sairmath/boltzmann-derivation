module

public import Boltzmann.HardSphere.ExtendedSeparationFinite
public import Boltzmann.HardSphere.Proposition45
public import Boltzmann.HardSphere.ExtendedPairSeparationAE

/-!
# Remark 4.2 on the regular extended trajectories

The paper's convention on printed p. 5 removes exceptional initial states
also for modified dynamics. Remark 4.2 (p. 35) and Appendix A (p. 187)
are formalized here on that regular domain, retaining the non-strict
distance inequality and the original incoming event values.

The finite-interval argument is proved from the actual E certificate in
`ExtendedSeparationInterval` and `ExtendedSeparationFinite`. This module
passes to all horizons and then to one common full-measure initial set.

The total-input AE interface now uses the proved arbitrary-start separation
theorem from `ExtendedPairSeparationAE`, through the original input's
one-way restriction to guarded AE certificates. No supplementary contact
regularity premise is required. The same original selected trajectory is
used throughout. Pointwise conclusions without a contact supplement use an
explicit enlarged null set; no claim is made that the original exceptional
set already contains the additional internally proved null exceptional set.

The earlier finite-horizon and original-set pointwise lemmas with matching
contact hypotheses remain as sufficient conditional results for compatibility.
Their hypotheses are not used by the strengthened AE conclusions below.
-/

@[expose] public section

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

/-- A legacy sufficient condition for pointwise separation off the original
exceptional set. It excludes shared-particle triple contacts, independently
of any radial sign. The AE conclusions below no longer require this
supplement: their geometric nullity is proved in `ExtendedPairSeparationAE`. -/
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
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    ∀ᵐ z0, ExtendedSeparationPreserved (extended.certificate z0) := by
  filter_upwards [input.toAERegularityInput.ae_allExtendedCertificates_separationPreserved]
    with z0 preserved
  exact preserved (extended.certificate z0)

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
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    ∀ᵐ z0, Boltzmann.Nonoverlap epsilon z0 → ∀ t : ℝ≥0,
      Boltzmann.Nonoverlap epsilon ((extended.certificate z0).trajectory t) := by
  filter_upwards [input.extended_separationPreserved_ae] with z0 preserved
  intro initial t i j hij
  apply preserved i j hij 0 t bot_le
  simpa only [(extended.certificate z0).initial] using initial i j hij

/-- Both assertions of Remark 4.2 hold together outside the same one null
set. This asserts nothing about selected certificates on that exceptional set. -/
theorem extended_separation_and_nonoverlap_ae
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    ∀ᵐ z0, ExtendedSeparationPreserved (extended.certificate z0) ∧
      (Boltzmann.Nonoverlap epsilon z0 → ∀ t : ℝ≥0,
        Boltzmann.Nonoverlap epsilon ((extended.certificate z0).trajectory t)) := by
  filter_upwards [input.extended_separationPreserved_ae] with z0 preserved
  refine ⟨preserved, ?_⟩
  intro initial t i j hij
  apply preserved i j hij 0 t bot_le
  simpa only [(extended.certificate z0).initial] using initial i j hij

/-- The original exceptional set together with the internally proved null
set where arbitrary-start separation fails for some genuine E certificate.
This explicit enlargement supports pointwise conclusions without a contact
supplement. Its nullity is a theorem, not an additional input. -/
def extendedSeparationExceptionalSet
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    Set (Boltzmann.Configuration d N) :=
  input.exceptional ∪ {z0 | ¬ ∀ certificate : ExtendedDynamicsCertificate epsilon z0,
    ExtendedSeparationPreserved certificate}

/-- The new pointwise regular domain is contained in the original one. -/
theorem exceptional_subset_extendedSeparationExceptionalSet
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    input.exceptional ⊆ input.extendedSeparationExceptionalSet :=
  Set.subset_union_left

/-- The explicit enlargement remains a single initial-state null set,
using the proved all-certificate AE theorem and the original Alexander input. -/
theorem extendedSeparationExceptionalSet_null
    (input : Proposition45AlexanderRegularityInput reading context extended truncated) :
    volume input.extendedSeparationExceptionalSet = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    input.toAERegularityInput.ae_allExtendedCertificates_separationPreserved]
    with z0 outside preserved
  rintro (exceptional | failure)
  · exact outside exceptional
  · exact failure preserved

/-- Every genuine E certificate preserves separation off the explicit
enlarged exceptional set; this does not assert the conclusion on the old
set's complement alone. -/
theorem allExtendedCertificates_separationPreserved_off_extendedSeparationExceptionalSet
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (z0 : Boltzmann.Configuration d N)
    (outside : z0 ∉ input.extendedSeparationExceptionalSet)
    (certificate : ExtendedDynamicsCertificate epsilon z0) :
    ExtendedSeparationPreserved certificate := by
  have preserved : ∀ candidate : ExtendedDynamicsCertificate epsilon z0,
      ExtendedSeparationPreserved candidate :=
    Classical.not_not.mp (fun failure => outside (Or.inr failure))
  exact preserved certificate

/-- The same originally selected trajectory preserves non-strict separation
outside the explicitly enlarged null set, without supplementary geometry. -/
theorem extended_separationPreserved_off_extendedSeparationExceptionalSet
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (z0 : Boltzmann.Configuration d N)
    (outside : z0 ∉ input.extendedSeparationExceptionalSet) :
    ExtendedSeparationPreserved (extended.certificate z0) :=
  input.allExtendedCertificates_separationPreserved_off_extendedSeparationExceptionalSet
    z0 outside (extended.certificate z0)

/-- The original selected trajectory preserves the closed `D_N` off the
same enlarged null set, for every later time including collision endpoints. -/
theorem extended_nonoverlap_off_extendedSeparationExceptionalSet
    (input : Proposition45AlexanderRegularityInput reading context extended truncated)
    (z0 : Boltzmann.Configuration d N)
    (outside : z0 ∉ input.extendedSeparationExceptionalSet)
    (initial : Boltzmann.Nonoverlap epsilon z0) (t : ℝ≥0) :
    Boltzmann.Nonoverlap epsilon ((extended.certificate z0).trajectory t) := by
  intro i j hij
  apply input.extended_separationPreserved_off_extendedSeparationExceptionalSet
    z0 outside i j hij 0 t bot_le
  simpa only [(extended.certificate z0).initial] using initial i j hij

end Proposition45AlexanderRegularityInput

end

end Boltzmann.HardSphere
