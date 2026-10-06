module

public import Boltzmann.Estimates.Section92NormalizedRegularReadback
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Section92OriginalPlusNoTwo

/-!
# The actual normalized regular source enters the qualified I2 input

The forest replacements of the original corrected regular source retain
its raw incidence, layers, labels, density, physical epsilon and layer
width. Their actual new link identities supply the qualified relaxed
input. Its whole PLUS magnitude is pointwise the replacement input already
used in the original associated-measure majorant, with the original gain
scalar occurring once. No standard admissible proxy or fiber-null premise
is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92QualifiedRegularNormalization

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.Section10
open Boltzmann.HardSphere
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Section92NormalizedRegularReadback Section92OriginalPlusNormalization
open scoped BigOperators ENNReal

noncomputable section

private theorem actualRegularLinkQualification
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell))
    (candidate : Candidate original.molecule) :
    Proposition97Qualified.RegularLinkQualification
      (normalizedSource original member.1 member.2.2.2.2.2.1.2 candidate) :=
  ⟨qualified_atMostTwoLinksPerEnd original member.1 member.2.2.2.2.2.1.2 candidate,
    actual_gain_or_one_two_links original member.1 member.2.2.2.2.2.1.2 candidate⟩

/-- The actual normalized regular source has the qualified membership at
the same original fParameters. NoTwo is read from its unchanged raw incidence. -/
theorem actual_regular_candidate_qualifiedMember
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell))
    (noTwo : original.molecule.data.incidence.NoTwoOvSegments)
    (candidate : Candidate original.molecule) :
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (normalizedSource original member.1 member.2.2.2.2.2.1.2 candidate) := by
  refine ⟨exactIsFRepresentative original (parameters.fParameters ell) member
    member.1 member.2.2.2.2.2.1.2 candidate, ?_⟩
  exact ⟨noTwo, actualRegularLinkQualification parameters ell original member candidate⟩

/-- The qualified input reads relaxed factors on the actual normalized
link identities and preserves every other original physical input field. -/
def actualRegularCandidateInput
    {d : ℕ} (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell))
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d parameters.epsilon) :
    Proposition97Qualified.QualifiedSourceInput
      (normalizedSource original member.1 member.2.2.2.2.2.1.2 candidate)
      .regular d parameters.epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := fun link =>
    boundary (linkEquiv original.molecule member.1 member.2.2.2.2.2.1.2 candidate link).1
  presentations := input.presentations

/-- The typed qualified whole PLUS input is exactly the same relaxed
replacement integrand at every original real associated state. -/
theorem actualRegularCandidateInput_originalPlusQ_eq_relaxed
    {d : ℕ} (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell))
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d parameters.epsilon)
    (state : Definition73RealAssociatedVariables d original.molecule.data.incidence) :
    (actualRegularCandidateInput parameters ell original member candidate boundary input).originalPlusQ
        state =
      relaxedCandidatePlusInput original.molecule input.full member.1 original.gain input.labels
        boundary input.tau parameters.epsilon input.fA candidate state := by
  have linkValue (z : Boltzmann.Configuration d original.molecule.data.incidence.lineCount) :
      (actualRegularCandidateInput parameters ell original member candidate boundary input).linkValue z =
        initialLinkReplacementFactor original.molecule member.1 input.labels boundary
          parameters.epsilon z candidate.1 := by
    change (∏ link : original.molecule.data.incidence.Link,
      initialLinkRelaxedFactor
        (boundary (linkEquiv original.molecule member.1 member.2.2.2.2.2.1.2 candidate link).1)
        d parameters.epsilon
        (initialLinkDistance
          (wellFormed original.molecule member.1 member.2.2.2.2.2.1.2 candidate)
          input.labels z link)) = _
    exact (replacementFactor_eq_actual_relaxed_link_product original.molecule member.1
      member.2.2.2.2.2.1.2 candidate input.labels boundary parameters.epsilon z).symm
  let bottom := definition73BottomEndPhaseRestriction
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state).1
  unfold Proposition97Qualified.QualifiedSourceInput.originalPlusQ relaxedCandidatePlusInput
  change original.gain.factor d parameters.epsilon *
      (if state.2 ∈ definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau then
        (actualRegularCandidateInput parameters ell original member candidate boundary input).bottomWeight
          bottom
      else 0) =
    if state.2 ∈ definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau then
      InitialGainNormalization.factor original.molecule original.gain member.1 input.labels boundary
        parameters.epsilon
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          original.molecule.wellFormed.lineEndWellFormed input.labels d bottom) candidate.1 *
        bottomDensityProduct original.molecule member.1.symm.le input.tau input.fA bottom
    else 0
  by_cases inside : state.2 ∈
      definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau
  · rw [ite_eq_left inside, ite_eq_left inside]
    unfold Proposition97Qualified.QualifiedSourceInput.bottomWeight
    rw [linkValue]
    unfold InitialGainNormalization.factor bottomDensityProduct
    exact (mul_assoc _ _ _).symm
  · rw [ite_eq_right inside, ite_eq_right inside, mul_zero]

/-- The original complete NN functional is majorized by the fixed typed
qualified candidate inputs on the same full regular associated measure.
The triangle smallness is supplied by the actual uniform support threshold. -/
theorem original_plus_gain_lintegral_le_typed_candidate_sum
    {d : ℕ} (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell))
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d parameters.epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (small : parameters.epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d parameters.epsilon
      (initialLinkLabelSet original.molecule).card) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d parameters.epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full member.1.symm.le input.labels input.tau
            input.fA input.initialLinks) state)) ≤
      ∑ candidate : Candidate original.molecule,
        schedule.definition73FullRegularAssociatedLIntegral input.full
          original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
          (fun state => ENNReal.ofReal
            ((actualRegularCandidateInput parameters ell original member candidate boundary input).originalPlusQ
              state)) := by
  simpa only [actualRegularCandidateInput_originalPlusQ_eq_relaxed] using
    (original_plus_gain_lintegral_le_candidate_sum original.molecule input.full member.1
      member.2.2.2.2.2.1.2 original.gain input.labels boundary input.presentations schedule
      input.tau parameters.epsilon_positive small supportSmall input.fA input.initialLinks)

/-- The whole original functional either enters the genuinely qualified
candidate family or vanishes on its original physical collision measure.
NoTwo is produced on this whole measure, never assumed on a fixed fiber. -/
theorem original_plus_gain_lintegral_le_eligible_candidate_sum
    {d : ℕ} (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell))
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d parameters.epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (small : parameters.epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d parameters.epsilon
      (initialLinkLabelSet original.molecule).card) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d parameters.epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full member.1.symm.le input.labels input.tau
            input.fA input.initialLinks) state)) ≤
      if original.molecule.data.incidence.NoTwoOvSegments then
        ∑ candidate : Candidate original.molecule,
          schedule.definition73FullRegularAssociatedLIntegral input.full
            original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
            (fun state => ENNReal.ofReal
              ((actualRegularCandidateInput parameters ell original member candidate boundary input).originalPlusQ
                state))
      else 0 := by
  classical
  by_cases noTwo : original.molecule.data.incidence.NoTwoOvSegments
  · rw [ite_eq_left noTwo]
    exact original_plus_gain_lintegral_le_typed_candidate_sum parameters ell original member
      boundary input schedule small supportSmall
  · rw [ite_eq_right noTwo]
    exact le_of_eq (Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      original.molecule.data original.molecule.wellFormed input.dimension input.full
      member.1.symm.le input.labels input.presentations schedule input.tau parameters.epsilon
      parameters.epsilon_positive input.fA input.initialLinks original.gain noTwo)

end

end Boltzmann.Estimates.Section92QualifiedRegularNormalization
