module

public import Boltzmann.Estimates.Section92NormalizedErrorQualification
public import Boltzmann.Estimates.Section92NormalizedRegularReadback
public import Boltzmann.Estimates.Section92OriginalPlusNormalization
public import Boltzmann.Estimates.Section92OriginalPlusNoTwo
public import Boltzmann.Estimates.Prop97NormalizedErrorInterface

/-!
# The original error PLUS magnitude enters its actual normalized candidates

The original admissible factor is majorized on the original full real
carrier. The finite candidates read relaxed factors on their actual new
link identities. Physical epsilon, tau, every bottom density, the original
regular associated measure and its epsilon prefactor are retained. The
original gain scalar occurs once. The pointwise and whole majorants reuse
the existing genuine Proposition 10.1 normalization.

The new input uses the relaxed physical chart, while its Member is the
error family of the candidate. No regular membership or endpoint-degree
hypothesis is added to the original error data. Blueprint's signed raw Q
is not identified with the magnitude PLUS Q used here. Truncation-error
membership is retained separately and is not cast into bounded Ferr.
No operation-word producer, (9.51) estimate, or integral rate is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92QualifiedNormalizedErrorSource

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.Section10
open Boltzmann.HardSphere
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Section92NormalizedRegularReadback Section92OriginalPlusNormalization
open scoped BigOperators ENNReal

noncomputable section

/-- Only the link-factor chart changes. All physical source fields come
from the original input, and the actual link boundary is read by its
proved identity enumeration. This assumes no regular-family membership. -/
def actualNormalizedErrorCandidateInput
    {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon) :
    Proposition97NormalizedError.SourceInput
      (normalizedSource original lowest forest candidate) d epsilon where
  toQualifiedSourceInput :=
    { dimension := input.dimension
      full := input.full
      lowest := input.lowest
      labels := input.labels
      tau := input.tau
      fA := input.fA
      initialLinks := fun link =>
        boundary (linkEquiv original.molecule lowest forest candidate link).1
      presentations := input.presentations }

/-- The normalized-error Q is the actual replacement magnitude on every
original phase and clock, including the original time zero extension. -/
theorem actualNormalizedErrorCandidateInput_originalPlusQ_eq_relaxed
    {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (state : Definition73RealAssociatedVariables d original.molecule.data.incidence) :
    (actualNormalizedErrorCandidateInput original lowest forest candidate boundary input).originalPlusQ
        state =
      relaxedCandidatePlusInput original.molecule input.full lowest original.gain input.labels
        boundary input.tau epsilon input.fA candidate state := by
  have linkValue (z : Boltzmann.Configuration d original.molecule.data.incidence.lineCount) :
      (actualNormalizedErrorCandidateInput original lowest forest candidate boundary
          input).toQualifiedSourceInput.linkValue z =
        initialLinkReplacementFactor original.molecule lowest input.labels boundary
          epsilon z candidate.1 := by
    change (∏ link : original.molecule.data.incidence.Link,
      initialLinkRelaxedFactor
        (boundary (linkEquiv original.molecule lowest forest candidate link).1) d epsilon
        (initialLinkDistance (wellFormed original.molecule lowest forest candidate)
          input.labels z link)) = _
    exact (replacementFactor_eq_actual_relaxed_link_product original.molecule lowest forest
      candidate input.labels boundary epsilon z).symm
  let bottom := definition73BottomEndPhaseRestriction
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state).1
  unfold Proposition97NormalizedError.SourceInput.originalPlusQ
    Proposition97Qualified.QualifiedSourceInput.originalPlusQ relaxedCandidatePlusInput
  change original.gain.factor d epsilon *
      (if state.2 ∈ definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau then
        (actualNormalizedErrorCandidateInput original lowest forest candidate boundary
          input).toQualifiedSourceInput.bottomWeight bottom
      else 0) =
    if state.2 ∈ definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau then
      InitialGainNormalization.factor original.molecule original.gain lowest input.labels boundary
        epsilon
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          original.molecule.wellFormed.lineEndWellFormed input.labels d bottom) candidate.1 *
        bottomDensityProduct original.molecule lowest.symm.le input.tau input.fA bottom
    else 0
  by_cases inside : state.2 ∈
      definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau
  · rw [ite_eq_left inside, ite_eq_left inside]
    unfold Proposition97Qualified.QualifiedSourceInput.bottomWeight
    rw [linkValue]
    unfold InitialGainNormalization.factor bottomDensityProduct
    exact (mul_assoc _ _ _).symm
  · rw [ite_eq_right inside, ite_eq_right inside, mul_zero]

/-- Measurability is inherited from the original-carrier replacement
integrand, not postulated as an input equality. -/
theorem measurable_actualNormalizedErrorCandidateInput_originalPlusQ
    {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon) :
    Measurable
      (actualNormalizedErrorCandidateInput original lowest forest candidate boundary
        input).originalPlusQ := by
  have same : (actualNormalizedErrorCandidateInput original lowest forest candidate boundary
        input).originalPlusQ =
      relaxedCandidatePlusInput original.molecule input.full lowest original.gain input.labels
        boundary input.tau epsilon input.fA candidate := by
    funext state
    exact actualNormalizedErrorCandidateInput_originalPlusQ_eq_relaxed original lowest forest
      candidate boundary input state
  rw [same]
  exact measurable_relaxedCandidatePlusInput original.molecule input.full lowest original.gain
    input.labels boundary input.tau epsilon input.fA candidate

/-- Every actual bounded Ferr candidate has the new error membership.
The link qualification is produced on the candidate and NoTwo reads its
unchanged incidence. Neither is a new endpoint condition on raw Ferr. -/
theorem actual_error_candidate_member
    (parameters : MoleculeData.Definition320Parameters) (original : InitialGainMolecule)
    (member : original.ExactIsFErrorRepresentativeBounded parameters)
    (noTwo : original.molecule.data.incidence.NoTwoOvSegments)
    (candidate : Candidate original.molecule) :
    Proposition97NormalizedError.Member parameters
      (normalizedSource original member.1.1 member.1.2.2.2.2.2.2.1.2 candidate) := by
  refine ⟨⟨?_, ⟨noTwo, trivial⟩⟩, ?_⟩
  · exact Section92NormalizedErrorQualification.exactIsFErrorRepresentativeBounded original
      parameters member member.1.1 member.1.2.2.2.2.2.2.1.2 candidate
  · exact Section92NormalizedErrorQualification.candidate_linkQualification original member.1.1
      member.1.2.2.2.2.2.2.1.2 candidate

/-- Ftrc.err keeps its own exceptional top predicate. Its actual normalized
link qualification is available without claiming the bounded Ferr Member
or a truncation-error (9.51) producer. -/
theorem actual_truncation_candidate_qualification
    (parameters : MoleculeData.Definition320Parameters) (original : InitialGainMolecule)
    (member : original.ExactIsFTruncationErrorRepresentative parameters)
    (noTwo : original.molecule.data.incidence.NoTwoOvSegments)
    (candidate : Candidate original.molecule) :
    let target := normalizedSource original member.1 member.2.2.2.2.2.2.1 candidate
    target.ExactIsFTruncationErrorRepresentative parameters ∧
      target.molecule.data.incidence.NoTwoOvSegments ∧
      Proposition97Qualified.RegularLinkQualification target := by
  refine ⟨?_, noTwo, ?_⟩
  · exact Section92NormalizedErrorQualification.exactIsFTruncationErrorRepresentative original
      parameters member member.1 member.2.2.2.2.2.2.1 candidate
  · exact Section92NormalizedErrorQualification.candidate_linkQualification original member.1
      member.2.2.2.2.2.2.1 candidate

/-- Pointwise domination of the original complete magnitude PLUS Q by the
fixed actual normalized-error inputs. The original scalar is paid once. -/
theorem original_plus_gain_le_typed_candidate_sum
    {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet original.molecule).card)
    (state : Definition73RealAssociatedVariables d original.molecule.data.incidence) :
    ENNReal.ofReal (original.gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full lowest.symm.le input.labels input.tau
            input.fA input.initialLinks) state) ≤
      ∑ candidate : Candidate original.molecule,
        ENNReal.ofReal
          ((actualNormalizedErrorCandidateInput original lowest forest candidate boundary
            input).originalPlusQ state) := by
  simpa only [actualNormalizedErrorCandidateInput_originalPlusQ_eq_relaxed] using
    (original_plus_gain_le_candidate_sum original.molecule input.full lowest forest original.gain
      input.labels boundary input.tau positive small supportSmall input.fA input.initialLinks state)

/-- The finite typed transfer keeps the literal original collision measure,
physical epsilon prefactor, full carrier, tau, schedule and presentations. -/
theorem original_plus_gain_lintegral_le_typed_candidate_sum
    {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet original.molecule).card) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full lowest.symm.le input.labels input.tau
            input.fA input.initialLinks) state)) ≤
      ∑ candidate : Candidate original.molecule,
        schedule.definition73FullRegularAssociatedLIntegral input.full
          original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
          (fun state => ENNReal.ofReal
            ((actualNormalizedErrorCandidateInput original lowest forest candidate boundary
              input).originalPlusQ state)) := by
  simpa only [actualNormalizedErrorCandidateInput_originalPlusQ_eq_relaxed] using
    (original_plus_gain_lintegral_le_candidate_sum original.molecule input.full lowest forest
      original.gain input.labels boundary input.presentations schedule input.tau positive small
      supportSmall input.fA input.initialLinks)

/-- Both error predicates can enter the actual candidate family when
NoTwo holds. Its violation has zero original whole contribution by the
already proved measure theorem, with no restriction to a fixed fiber. -/
theorem original_plus_gain_lintegral_le_eligible_candidate_sum
    {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet original.molecule).card) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full lowest.symm.le input.labels input.tau
            input.fA input.initialLinks) state)) ≤
      if original.molecule.data.incidence.NoTwoOvSegments then
        ∑ candidate : Candidate original.molecule,
          schedule.definition73FullRegularAssociatedLIntegral input.full
            original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
            (fun state => ENNReal.ofReal
              ((actualNormalizedErrorCandidateInput original lowest forest candidate boundary
                input).originalPlusQ state))
      else 0 := by
  classical
  by_cases noTwo : original.molecule.data.incidence.NoTwoOvSegments
  · rw [ite_eq_left noTwo]
    exact original_plus_gain_lintegral_le_typed_candidate_sum original lowest forest boundary
      input schedule positive small supportSmall
  · rw [ite_eq_right noTwo]
    exact le_of_eq (Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      original.molecule.data original.molecule.wellFormed input.dimension input.full
      lowest.symm.le input.labels input.presentations schedule input.tau epsilon
      positive input.fA input.initialLinks original.gain noTwo)

end

end Boltzmann.Estimates.Section92QualifiedNormalizedErrorSource
