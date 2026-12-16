module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Section92OriginalPlusNoTwo

/-!
# The actual bounded error source enters qualified I2 unchanged

The error family retains its original admissible initial-link factor and
has no regular gain-or-one/two qualification. Its qualified input reads
the original complete PLUS magnitude at the same physical epsilon, layer
width, density and full real associated state. The original gain scalar
occurs once. NoTwo eligibility is handled on the whole original collision
measure: a violation has zero contribution, without restricting a null set
to any fixed fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92QualifiedErrorSource

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

/-- Actual bounded Ferr membership and the unchanged raw NoTwo predicate
supply the error I2 qualification, with no extra regular link condition. -/
theorem actual_bounded_error_qualifiedMember
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell))
    (noTwo : original.molecule.data.incidence.NoTwoOvSegments) :
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .error original :=
  ⟨member, ⟨noTwo, trivial⟩⟩

/-- Every original error input field is reused, including its actual
admissible initial-link value at the original physical epsilon. -/
def qualifiedErrorInput
    {d : ℕ} {epsilon : ℝ} {original : InitialGainMolecule}
    (input : Proposition97Blueprint.SourceInput original d epsilon) :
    Proposition97Qualified.QualifiedSourceInput original .error d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := input.initialLinks
  presentations := input.presentations

/-- The qualified error whole Q is pointwise the original PLUS magnitude
with one unchanged outside gain scalar; no density sign premise is needed. -/
theorem qualifiedErrorInput_originalPlusQ_eq_original_magnitude
    {d : ℕ} {epsilon : ℝ} {original : InitialGainMolecule}
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (state : Definition73RealAssociatedVariables d original.molecule.data.incidence) :
    (qualifiedErrorInput input).originalPlusQ state =
      original.gain.factor d epsilon * definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels
          input.tau input.fA input.initialLinks) state := by
  rw [definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight]
  rfl

/-- The typed error functional is exactly the original whole NN
functional, including its original epsilon prefactor and collision measure. -/
theorem qualifiedErrorInput_lintegral_eq_original
    {d : ℕ} {epsilon : ℝ} {original : InitialGainMolecule}
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (positive : 0 < epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
      (fun state => ENNReal.ofReal ((qualifiedErrorInput input).originalPlusQ state)) =
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels input.tau
            input.fA input.initialLinks) state)) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  congr 1
  apply lintegral_congr
  intro state
  rw [qualifiedErrorInput_originalPlusQ_eq_original_magnitude,
    ENNReal.ofReal_mul (original.gain.factor_pos d positive).le]

/-- The actual whole error contribution enters the same typed input when
NoTwo holds and vanishes on its original measure when NoTwo fails. -/
theorem actual_error_lintegral_eq_eligible_input
    {d : ℕ} (parameters : Proposition325Parameters) (original : InitialGainMolecule)
    (input : Proposition97Blueprint.SourceInput original d parameters.epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d parameters.epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels input.tau
            input.fA input.initialLinks) state)) =
    if original.molecule.data.incidence.NoTwoOvSegments then
      schedule.definition73FullRegularAssociatedLIntegral input.full
        original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
        (fun state => ENNReal.ofReal ((qualifiedErrorInput input).originalPlusQ state))
    else 0 := by
  classical
  by_cases noTwo : original.molecule.data.incidence.NoTwoOvSegments
  · rw [ite_eq_left noTwo]
    exact (qualifiedErrorInput_lintegral_eq_original input parameters.epsilon_positive schedule).symm
  · rw [ite_eq_right noTwo]
    exact Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      original.molecule.data original.molecule.wellFormed input.dimension input.full input.lowest
      input.labels input.presentations schedule input.tau parameters.epsilon
      parameters.epsilon_positive input.fA input.initialLinks original.gain noTwo

end

end Boltzmann.Estimates.Section92QualifiedErrorSource
