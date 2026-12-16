module

public import Boltzmann.Estimates.Section6InitialGainImageIntegralGrouping
public import Boltzmann.Estimates.Section6FirstErrorAttainedIntegralGrouping
public import Boltzmann.Estimates.Section6ActualFirstErrorSource
public import Boltzmann.Estimates.Section92QualifiedRegularNormalization
public import Boltzmann.Estimates.Section92QualifiedErrorSource
public import Boltzmann.Estimates.Section92QualifiedNormalizedErrorSource
public import Boltzmann.Estimates.Prop97PlusMagnitudeSupport

/-!
# Actual attained source families enter the fixed Proposition 9.7 interface

The selected representatives of the actual regular and bounded-error images
supply the physical inputs, roots, corrected profiles and natural caps. Genuine
link replacement candidates supply the published qualifications; a failed
NoTwo condition has zero contribution on the original whole collision measure.
The original error chart and the normalized error relaxed chart stay distinct.
These inputs are used by the actual source-family consumers of the Section 9.2
rates. The final Proposition 9.7 output estimate is a separate producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Prop97ActualSourceFamilyQualification

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5ActualMeasurableLayerApproximation Section6InitialGainImageIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Section92NormalizedRegularReadback Section92QualifiedRegularNormalization
open Boltzmann.Molecule.Section10
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound
open scoped ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ} {d : ℕ}
  (cap : H.card ≤ parameters.A ell.1)

/-- The actual attained regular representative supplies its own full
physical input. Every field uses the original parameters and datum. -/
def actualRegularImagePhysicalInput
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (target : ↥(fullSourceTargetImage cap)) :
    Proposition97Blueprint.SourceInput (fullSourceImageRepresentative cap target).1
      d parameters.epsilon where
  dimension := hd
  full := (fullSourceImageRepresentative cap target).2.2.1
  lowest := (fullSourceImageRepresentative cap target).2.1.1.symm.le
  labels := Identity.equivFin
  tau := parameters.tau
  fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  initialLinks := AdmissibleInitialLinkFactor.ofBoundary
    (fullSourceImageRepresentative cap target).1.molecule.wellFormed Identity.equivFin
    parameters.epsilon (fun _ => convention)
  presentations :=
    (fullSourceImageRepresentative cap target).1.molecule.wellFormed.definition73AtomBranchPresentationFamily

/-- The candidate relinks the selected actual source, retaining its raw
incidence, physical layers, labels and original selected gains. -/
def actualRegularImageCandidate
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    InitialGainMolecule :=
  let original := fullSourceImageRepresentative cap target
  normalizedSource original.1 original.2.1.1 original.2.1.2.2.2.2.2.1.2 candidate

/-- Read the relaxed factors on the genuine candidate's literal links;
the physical epsilon, tau and actual one-particle factors remain unchanged. -/
def actualRegularImageCandidateInput
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    Proposition97Qualified.QualifiedSourceInput (actualRegularImageCandidate cap target candidate)
      .regular d parameters.epsilon :=
  actualRegularCandidateInput parameters ell (fullSourceImageRepresentative cap target).1
    (fullSourceImageRepresentative cap target).2.1 candidate (fun _ => convention)
    (actualRegularImagePhysicalInput cap hd two f0 finite convention target)

/-- The candidate has the selected source's original literal terminal roots. -/
def actualRegularImageCandidateRoots
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    Proposition97Qualified.ExplicitRoots (actualRegularImageCandidate cap target candidate) where
  labels := H
  sameSource := (fullSourceImageRepresentative cap target).2.2.2

/-- The actual natural root cardinality is unchanged by link normalization. -/
theorem actualRegularImageCandidate_rootCard
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    Proposition97Qualified.rootCard (actualRegularImageCandidate cap target candidate) = H.card :=
  Proposition97Qualified.q97_qualified_rootCard_eq
    (actualRegularImageCandidateRoots cap target candidate)

/-- The true attained physical profile is retained, including corrected rho. -/
theorem actualRegularImageCandidate_profile
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    ((actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount,
      (actualRegularImageCandidate cap target candidate).definition71Rho) =
      regularImageProfile cap target := by
  let original := fullSourceImageRepresentative cap target
  change (original.1.molecule.data.incidence.atomCount,
    (normalizedSource original.1 original.2.1.1 original.2.1.2.2.2.2.2.1.2 candidate).definition71Rho) =
      (original.1.molecule.data.incidence.atomCount, original.1.definition71Rho)
  rw [normalized_correctedRho_eq_original]

/-- The source's original exact-F caps bound the same candidate carrier. -/
theorem actualRegularImageCandidate_rawBounds
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    (actualRegularImageCandidate cap target candidate).molecule.data.incidence.lineCount ≤
        (parameters.fParameters ell).exactFLineBound ∧
      (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount ≤
        (parameters.fParameters ell).exactFAtomBound :=
  Section6InitialGainSourceSize.regular_rawBounds parameters ell
    (fullSourceImageRepresentative cap target).1 (fullSourceImageRepresentative cap target).2.1

/-- The candidate input reads precisely the original physical layer width. -/
theorem actualRegularImageCandidateInput_aligned
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    Proposition97Qualified.ActualInputAligned parameters
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate) := rfl

/-- NoTwo is the only branch condition. All exact-F and link qualifications
are produced from the selected actual representative and genuine candidate. -/
theorem actualRegularImageCandidate_qualifiedMember
    (target : ↥(fullSourceTargetImage cap))
    (noTwo : (fullSourceImageRepresentative cap target).1.molecule.data.incidence.NoTwoOvSegments)
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule) :
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) :=
  actual_regular_candidate_qualifiedMember parameters ell
    (fullSourceImageRepresentative cap target).1 (fullSourceImageRepresentative cap target).2.1
    noTwo candidate

/-- The selected source's approved magnitude PLUS functional, with the
original gain paid once on its whole associated collision measure.
This is not an asserted identity with the geometric root mass. -/
def actualRegularImageFullPLUS
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (target : ↥(fullSourceTargetImage cap)) : ℝ≥0∞ :=
  let original := (fullSourceImageRepresentative cap target).1
  let input := actualRegularImagePhysicalInput cap hd two f0 finite convention target
  original.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    input.full original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
    input.originalPlusMagnitudeENNReal

/-- The actual regular image contributes zero on its original whole PLUS
measure, or every genuine normalization candidate supplies the fixed P9.7
qualified membership. No target qualification is an input premise. -/
theorem actualRegularImage_zero_or_candidatesQualified
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (target : ↥(fullSourceTargetImage cap)) :
    actualRegularImageFullPLUS cap hd two f0 finite convention target = 0 ∨
      ∀ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
        Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
          (actualRegularImageCandidate cap target candidate) := by
  classical
  by_cases noTwo : (fullSourceImageRepresentative cap target).1.molecule.data.incidence.NoTwoOvSegments
  · right
    intro candidate
    exact actualRegularImageCandidate_qualifiedMember cap target noTwo candidate
  · left
    let original := (fullSourceImageRepresentative cap target).1
    let input := actualRegularImagePhysicalInput cap hd two f0 finite convention target
    exact Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      original.molecule.data original.molecule.wellFormed hd input.full input.lowest input.labels
      input.presentations original.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      input.tau parameters.epsilon parameters.epsilon_positive input.fA input.initialLinks
      original.gain noTwo


/-- The actual bounded Ferr source pays its normalization candidate count
with its original natural caps and corrected rho. No regular-family cast
or upper bound on the whole rho is used. -/
theorem actual_boundedError_candidate_card_le_log_correctedRho
    (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) :
    (Fintype.card (Candidate original.molecule) : ℝ) ≤
      |Real.log parameters.epsilon| ^
        (2 * (parameters.proposition104SizeExponent : ℝ) * (original.definition71Rho : ℝ)) := by
  have logLarge : 1 ≤ |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have supportLine : (initialLinkLabelSet original.molecule).card ≤
      original.molecule.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact original.molecule.initialLinkParticleNumber_le_lineCount
  have cap :=
    (Section6InitialGainSourceSize.boundedError_rawBounds parameters ell original member).1
  have capLog :=
    (Section6InitialGainSourceSize.naturalCaps_logBounds parameters dimension small ell).1
  have size : ((initialLinkLabelSet original.molecule).card : ℝ) ≤
      |Real.log parameters.epsilon| ^ (parameters.proposition104SizeExponent : ℝ) := by
    rw [Real.rpow_natCast]
    exact (Nat.cast_le.mpr (supportLine.trans cap)).trans capLog
  have family := initialLinkReplacement_card_le_log (initialLinkLabelSet original.molecule)
    parameters.epsilon (parameters.proposition104SizeExponent : ℝ)
    ((initialLinkLabelSet original.molecule).card : ℝ)
    logLarge (Nat.cast_nonneg _) le_rfl size
  have subfamily : Fintype.card (Candidate original.molecule) ≤
      Fintype.card (InitialLinkReplacement
        (Equation571InitialVertex (initialLinkLabelSet original.molecule))) :=
    Fintype.card_le_of_injective (fun candidate : Candidate original.molecule => candidate.1)
      Subtype.val_injective
  have supportRho : ((initialLinkLabelSet original.molecule).card : ℝ) ≤
      (original.definition71Rho : ℝ) := by
    have linked := initialLinkLabelSet_card_le_definition71Rho original.molecule
    have corrected := original.definition71Rho_eq
    exact_mod_cast (show (initialLinkLabelSet original.molecule).card ≤
      original.definition71Rho by omega)
  exact (Nat.cast_le.mpr subfamily).trans (family.trans
    (Real.rpow_le_rpow_of_exponent_le logLarge
      (by have := Nat.cast_nonneg (α := ℝ) parameters.proposition104SizeExponent; nlinarith)))

/-- One threshold is fixed by dimension and L before epsilon, Gamma,
physical tau and the actual bounded Ferr data. The genuine retained error
caps supply the smallness required by the original PLUS normalizer. -/
theorem exists_actual_boundedError_support_threshold (d L : ℕ) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → 1 ≤ d →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        0 < parameters.epsilon → parameters.epsilon ≤ threshold →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule),
          original.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell) →
          InitialLinkSupportSmall d parameters.epsilon (initialLinkLabelSet original.molecule).card := by
  let exponent : ℕ := L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2
  obtain ⟨threshold, positive, payment⟩ :=
    exists_small_initialLinkSupport_of_log_bound d 1 (exponent : ℝ)
  refine ⟨threshold, positive, ?_⟩
  intro parameters sameDimension sameLength dimension logSmall epsilonPositive epsilonSmall
    ell original member
  have sameExponent : parameters.proposition104SizeExponent = exponent := by
    unfold Proposition325Parameters.proposition104SizeExponent
      Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    simp only [sameDimension, sameLength, exponent]
  have sourceSize :=
    (Section6InitialGainSourceSize.boundedError_rawBounds parameters ell original member).1
  have capSize := (Section6InitialGainSourceSize.naturalCaps_logBounds parameters
    (by simpa only [sameDimension] using dimension) logSmall ell).1
  have supportSize : (initialLinkLabelSet original.molecule).card ≤
      original.molecule.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact original.molecule.initialLinkParticleNumber_le_lineCount
  apply payment parameters.epsilon epsilonPositive epsilonSmall
  rw [one_mul, Real.rpow_natCast, ← sameExponent]
  exact (Nat.cast_le.mpr (supportSize.trans sourceSize)).trans capSize

section ActualErrorImageQualification

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (later : 2 ≤ ell.1) (hd : 2 ≤ d)
  (compatible : parameters.DimensionCompatible d) (rootCap : s ≤ parameters.A ell.1)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (convention : InitialLinkBoundaryConvention)

/-- The actual later Ferr image uses its own selected full representative,
original physical tau, actual fA, admissible initial factor and presentations. -/
def actualErrorImagePhysicalInput
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) :
    Proposition97Blueprint.SourceInput
      (errorSourceImageRepresentative later hd compatible rootCap target).1 d
      parameters.epsilon :=
  let representative := errorSourceImageRepresentative later hd compatible rootCap target
  let source := representative.1
  { dimension := hd
    full := representative.2.2.1
    lowest := representative.2.1.1.1.symm.le
    labels := Identity.equivFin
    tau := parameters.tau
    fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    initialLinks := AdmissibleInitialLinkFactor.ofBoundary source.molecule.wellFormed
      Identity.equivFin parameters.epsilon (fun _ => convention)
    presentations := source.molecule.wellFormed.definition73AtomBranchPresentationFamily }

/-- This is the complete original magnitude PLUS mass on its actual
whole collision measure, with its single gain scalar inside the integrand. -/
def actualErrorImageOriginalPlusMass
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) : ℝ≥0∞ :=
  let representative := errorSourceImageRepresentative later hd compatible rootCap target
  let source := representative.1
  let input := actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention target
  source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    input.full source.molecule.wellFormed.linePathWellFormed input.presentations
    parameters.epsilon input.originalPlusMagnitudeENNReal

/-- The existing actual PLUS image weight is unchanged. Moving its finite
gain scalar through the original lower integral is the only scalar readback. -/
theorem actualErrorImageOriginalPlusMass_eq_fullPLUS
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) :
    actualErrorImageOriginalPlusMass later hd compatible rootCap two f0 finite convention target =
      Section6ActualFirstErrorSource.actualFirstErrorImageFullPLUS later hd compatible rootCap
        (actualMeasurableLayerApproximation parameters hd two f0 finite) convention target := by
  unfold actualErrorImageOriginalPlusMass actualErrorImagePhysicalInput
    Proposition97Blueprint.SourceInput.originalPlusMagnitudeENNReal
    Section6ActualFirstErrorSource.actualFirstErrorImageFullPLUS
    RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_left_comm _ _ _

/-- NoTwo is decided internally on the actual raw incidence. Its failure
has zero original whole contribution; otherwise raw Ferr and every genuine
normalized Ferr candidate enter their respective published qualification heads. -/
theorem actualErrorImage_zero_or_qualifiedMembers
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) :
    actualErrorImageOriginalPlusMass later hd compatible rootCap two f0 finite convention target = 0 ∨
      let representative := errorSourceImageRepresentative later hd compatible rootCap target
      let source := representative.1
      Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .error source ∧
        ∀ candidate : Candidate source.molecule,
          Proposition97NormalizedError.Member (parameters.fParameters ell)
            (normalizedSource source representative.2.1.1.1
              representative.2.1.1.2.2.2.2.2.2.1.2 candidate) := by
  let representative := errorSourceImageRepresentative later hd compatible rootCap target
  let source := representative.1
  by_cases noTwo : source.molecule.data.incidence.NoTwoOvSegments
  · right
    refine ⟨Section92QualifiedErrorSource.actual_bounded_error_qualifiedMember parameters ell
      source representative.2.1 noTwo, ?_⟩
    intro candidate
    exact Section92QualifiedNormalizedErrorSource.actual_error_candidate_member
      (parameters.fParameters ell) source representative.2.1 noTwo candidate
  · left
    let input := actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention target
    change source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      input.full source.molecule.wellFormed.linePathWellFormed input.presentations
      parameters.epsilon input.originalPlusMagnitudeENNReal = 0
    exact Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      source.molecule.data source.molecule.wellFormed input.dimension input.full input.lowest
      input.labels input.presentations source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      input.tau parameters.epsilon parameters.epsilon_positive input.fA input.initialLinks source.gain noTwo

/-- Original roots, attained physical profile and retained error caps are
read from the same selected source. Normalized candidates preserve this
root/profile data and keep the same actual tau on their relaxed-link chart. -/
theorem actualErrorImage_input_readback
    (target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap)) :
    let representative := errorSourceImageRepresentative later hd compatible rootCap target
    let source := representative.1
    let input := actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention target
    Proposition97Qualified.ActualInputAligned parameters
        (Section92QualifiedErrorSource.qualifiedErrorInput input) ∧
      source.molecule.labels.rootLabelSet source.molecule.data.layers = Finset.Icc 1 s ∧
      Proposition97Qualified.rootCard source = s ∧
      (source.molecule.data.incidence.atomCount, source.definition71Rho) =
        Section6InitialGainImageIntegralGrouping.errorImageProfile later hd compatible rootCap target ∧
      (source.molecule.data.incidence.lineCount ≤ (parameters.fParameters ell).exactFLineBound ∧
        source.molecule.data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound) ∧
      ∀ candidate : Candidate source.molecule,
        let normalized := normalizedSource source representative.2.1.1.1
          representative.2.1.1.2.2.2.2.2.2.1.2 candidate
        normalized.molecule.labels.rootLabelSet normalized.molecule.data.layers = Finset.Icc 1 s ∧
          (normalized.molecule.data.incidence.atomCount, normalized.definition71Rho) =
            Section6InitialGainImageIntegralGrouping.errorImageProfile later hd compatible rootCap target ∧
          Proposition97Qualified.ActualInputAligned parameters
            (Section92QualifiedNormalizedErrorSource.actualNormalizedErrorCandidateInput source
              representative.2.1.1.1 representative.2.1.1.2.2.2.2.2.2.1.2 candidate
              (fun _ => convention) input).toQualifiedSourceInput := by
  let representative := errorSourceImageRepresentative later hd compatible rootCap target
  let source := representative.1
  have rootCount : Proposition97Qualified.rootCard source = s := by
    have original := Proposition97Qualified.q97_qualified_rootCard_eq
      (⟨Finset.Icc 1 s, representative.2.2.2⟩ : Proposition97Qualified.ExplicitRoots source)
    simpa using original
  refine ⟨rfl, representative.2.2.2, rootCount, rfl,
    Section6InitialGainSourceSize.boundedError_rawBounds parameters ell source representative.2.1, ?_⟩
  intro candidate
  refine ⟨representative.2.2.2, ?_, rfl⟩
  have rho := Section92NormalizedRegularReadback.normalized_correctedRho_eq_original source
    representative.2.1.1.1 representative.2.1.1.2.2.2.2.2.2.1.2 candidate
  change (source.molecule.data.incidence.atomCount,
    (normalizedSource source representative.2.1.1.1
      representative.2.1.1.2.2.2.2.2.2.1.2 candidate).definition71Rho) = _
  rw [rho]
  rfl

end ActualErrorImageQualification

section ActualFirstErrorQualification

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (convention : InitialLinkBoundaryConvention)

/-- The genuine first-error attained representative receives its original
empty gain. Its bounded Ferr, fullness and literal roots come from the
published actual source, without choosing another quotient representative. -/
def actualFirstErrorAttainedRepresentative
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) (Finset.Icc 1 s) :=
  let original := firstErrorAttainedRepresentative first rootCap target
  let facts := firstErrorAttainedRepresentative_spec first rootCap target
  ⟨InitialGainMolecule.ofMolecule original.1,
    (InitialGainMolecule.ofMolecule_exactIsFErrorRepresentativeBounded
      (parameters.fParameters ell) original.1).mpr original.2,
    facts.2.1, facts.2.2⟩

/-- The selected first-error source uses the actual fA and physical tau,
its canonical full chart and original admissible initial-link convention. -/
def actualFirstErrorAttainedPhysicalInput
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    Proposition97Blueprint.SourceInput
      (actualFirstErrorAttainedRepresentative first rootCap target).1 d parameters.epsilon :=
  let representative := actualFirstErrorAttainedRepresentative first rootCap target
  let source := representative.1
  { dimension := hd
    full := representative.2.2.1
    lowest := representative.2.1.1.1.symm.le
    labels := Identity.equivFin
    tau := parameters.tau
    fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    initialLinks := AdmissibleInitialLinkFactor.ofBoundary source.molecule.wellFormed
      Identity.equivFin parameters.epsilon (fun _ => convention)
    presentations := source.molecule.wellFormed.definition73AtomBranchPresentationFamily }

/-- The same attained full source has its original complete magnitude
PLUS mass. This definition does not identify it with its geometric majorant. -/
def actualFirstErrorAttainedOriginalPlusMass
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) : ℝ≥0∞ :=
  let representative := actualFirstErrorAttainedRepresentative first rootCap target
  let source := representative.1
  let input := actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite convention target
  source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    input.full source.molecule.wellFormed.linePathWellFormed input.presentations
    parameters.epsilon input.originalPlusMagnitudeENNReal

/-- Raw NoTwo eligibility is decided on the same first-error source.
Failure gives zero original whole PLUS mass; success produces original
bounded Ferr and every actual normalized-error candidate qualification. -/
theorem actualFirstErrorAttained_zero_or_qualifiedMembers
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    actualFirstErrorAttainedOriginalPlusMass first rootCap hd two f0 finite convention target = 0 ∨
      let representative := actualFirstErrorAttainedRepresentative first rootCap target
      let source := representative.1
      Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .error source ∧
        ∀ candidate : Candidate source.molecule,
          Proposition97NormalizedError.Member (parameters.fParameters ell)
            (normalizedSource source representative.2.1.1.1
              representative.2.1.1.2.2.2.2.2.2.1.2 candidate) := by
  let representative := actualFirstErrorAttainedRepresentative first rootCap target
  let source := representative.1
  by_cases noTwo : source.molecule.data.incidence.NoTwoOvSegments
  · right
    refine ⟨Section92QualifiedErrorSource.actual_bounded_error_qualifiedMember parameters ell
      source representative.2.1 noTwo, ?_⟩
    intro candidate
    exact Section92QualifiedNormalizedErrorSource.actual_error_candidate_member
      (parameters.fParameters ell) source representative.2.1 noTwo candidate
  · left
    let input := actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite convention target
    change source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      input.full source.molecule.wellFormed.linePathWellFormed input.presentations
      parameters.epsilon input.originalPlusMagnitudeENNReal = 0
    exact Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      source.molecule.data source.molecule.wellFormed input.dimension input.full input.lowest
      input.labels input.presentations source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      input.tau parameters.epsilon parameters.epsilon_positive input.fA input.initialLinks source.gain noTwo

/-- The first-error profile is precisely the existing attained empty-gain
profile. Original and normalized inputs keep the same roots and physical
tau, while bounded Ferr membership supplies the genuine retained caps. -/
theorem actualFirstErrorAttained_input_readback
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    let representative := actualFirstErrorAttainedRepresentative first rootCap target
    let source := representative.1
    let input := actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite convention target
    Proposition97Qualified.ActualInputAligned parameters
        (Section92QualifiedErrorSource.qualifiedErrorInput input) ∧
      source.gain.ends = ∅ ∧
      source.molecule.labels.rootLabelSet source.molecule.data.layers = Finset.Icc 1 s ∧
      Proposition97Qualified.rootCard source = s ∧
      (source.molecule.data.incidence.atomCount, source.definition71Rho) =
        Section6FirstErrorAttainedIntegralGrouping.firstErrorAttainedProfile first rootCap target ∧
      (source.molecule.data.incidence.lineCount ≤ (parameters.fParameters ell).exactFLineBound ∧
        source.molecule.data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound) ∧
      ∀ candidate : Candidate source.molecule,
        let normalized := normalizedSource source representative.2.1.1.1
          representative.2.1.1.2.2.2.2.2.2.1.2 candidate
        normalized.molecule.labels.rootLabelSet normalized.molecule.data.layers = Finset.Icc 1 s ∧
          (normalized.molecule.data.incidence.atomCount, normalized.definition71Rho) =
            Section6FirstErrorAttainedIntegralGrouping.firstErrorAttainedProfile first rootCap target ∧
          Proposition97Qualified.ActualInputAligned parameters
            (Section92QualifiedNormalizedErrorSource.actualNormalizedErrorCandidateInput source
              representative.2.1.1.1 representative.2.1.1.2.2.2.2.2.2.1.2 candidate
              (fun _ => convention) input).toQualifiedSourceInput := by
  let representative := actualFirstErrorAttainedRepresentative first rootCap target
  let source := representative.1
  have rootCount : Proposition97Qualified.rootCard source = s := by
    have original := Proposition97Qualified.q97_qualified_rootCard_eq
      (⟨Finset.Icc 1 s, representative.2.2.2⟩ : Proposition97Qualified.ExplicitRoots source)
    simpa using original
  refine ⟨rfl, rfl, representative.2.2.2, rootCount, rfl,
    Section6InitialGainSourceSize.boundedError_rawBounds parameters ell source representative.2.1, ?_⟩
  intro candidate
  refine ⟨representative.2.2.2, ?_, rfl⟩
  have rho := Section92NormalizedRegularReadback.normalized_correctedRho_eq_original source
    representative.2.1.1.1 representative.2.1.1.2.2.2.2.2.2.1.2 candidate
  change (source.molecule.data.incidence.atomCount,
    (normalizedSource source representative.2.1.1.1
      representative.2.1.1.2.2.2.2.2.2.1.2 candidate).definition71Rho) = _
  rw [rho]
  rfl

end ActualFirstErrorQualification

end
end Boltzmann.Estimates.Prop97ActualSourceFamilyQualification
