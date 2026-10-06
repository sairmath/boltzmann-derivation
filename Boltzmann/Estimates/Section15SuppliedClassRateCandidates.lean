module

public import Boltzmann.Estimates.Section15SuppliedClassRate
public import Boltzmann.Estimates.Section92QualifiedRegularNormalization
public import Boltzmann.Estimates.Section92NormalizedRegularReadback
public import Boltzmann.Estimates.Section15QuantitativeCountFiber
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalCarriers
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# Section 15 supplied class rate: the Proposition 10.1 candidates of a whole class (B6.5c)

Locked source: arXiv:2408.07818v3, Proposition 10.1 (the normalization of the initial links,
printed pp. 95--96), the proof of Proposition 6.3 assuming Proposition 15.1 (printed p. 178:
"By the same proof of Proposition 6.2 (in Section 9.2)"), whose Section 9.2 analysis enters
through the Proposition 10.1 candidates of each molecule, and Definition 7.3 / (7.6) (printed
p. 64).

FRONT's whole-class PLUS of a truncation class is the actual all-bottom PLUS of its
quotient-out representative `M` (gain scalar once, the original admissible initial-link factor
with the `near` convention, the canonical schedule and presentations, `τ` and `f^A`). This
module majorizes it by the sum, over the Proposition 10.1 candidates of `M`, of the normalized
whole integral of the REGULAR qualified input of each candidate (the relaxed link factor on the
candidate's actual new link identities), on the literal canonical source measure of `M`
(`ActualNativeFreeSpine.actualSource`). This is the regular-family analog of
`Section92QualifiedRegularNormalization.original_plus_gain_lintegral_le_typed_candidate_sum`,
with the regular membership replaced by the lowest layer and the bottom forest of the truncation
representative (the only two facts that proof reads).

## What is proved

* `candidateInput`, `candidateInput_originalPlusQ_eq_relaxed`,
  `original_plus_gain_lintegral_le_candidate_input_sum`: the regular qualified input of a
  candidate, for any source with `ellLo = 1` and a bottom initial-link forest, and the typed
  candidate decomposition.
* `wholeClassSourceInput`, `wholeClassCandidateInput`: FRONT's physical input of the
  quotient-out representative of a whole class, and the regular input of each of its candidates
  (`Section15ClassCoverage.wholeClassCandidate`).
* `wholeClassPLUS_le_candidate_sum`: **B6.5c**, the whole-class PLUS is at most the candidate
  sum of normalized whole integrals on the canonical source measure.
* `exists_truncation_support_threshold`: the Proposition 10.1 smallness of the initial-link
  support, below one threshold fixed by `d` and `L`, for every source with the count clauses.
* `candidate_card_le_log_removalRho`: the candidate count is at most
  `|log ε|^(2 e ρ(M°))`, `e = proposition104SizeExponent + 1`, where `M°` is the removal of the
  isolated empty top roots of any candidate (the lines of the initial-link support are never
  removed).

## Nonclaims

No candidate is bounded; no removal identity, Output, leaf sum or class rate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateCandidates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open Boltzmann.Statistical
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Section92NormalizedRegularReadback Section92OriginalPlusNormalization
open Section6ActualPositiveLayerTruncationClassReadback Section15ClassCoverage
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ## The regular input of a candidate -/

section Input

variable {d : ℕ} {epsilon : ℝ}

/-- The regular qualified input of a Proposition 10.1 candidate: the relaxed factors read on the
candidate's actual new link identities; every other field is the original input's. -/
def candidateInput (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon) :
    Proposition97Qualified.QualifiedSourceInput
      (normalizedSource original lowest forest candidate) .regular d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := fun link => boundary (linkEquiv original.molecule lowest forest candidate link).1
  presentations := input.presentations

/-- The regular candidate input is exactly the relaxed replacement integrand at every original
real associated state (the proof of
`Section92QualifiedRegularNormalization.actualRegularCandidateInput_originalPlusQ_eq_relaxed`). -/
theorem candidateInput_originalPlusQ_eq_relaxed (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (state : Definition73RealAssociatedVariables d original.molecule.data.incidence) :
    (candidateInput original lowest forest candidate boundary input).originalPlusQ state =
      relaxedCandidatePlusInput original.molecule input.full lowest original.gain input.labels
        boundary input.tau epsilon input.fA candidate state := by
  have linkValue (z : Boltzmann.Configuration d original.molecule.data.incidence.lineCount) :
      (candidateInput original lowest forest candidate boundary input).linkValue z =
        initialLinkReplacementFactor original.molecule lowest input.labels boundary
          epsilon z candidate.1 := by
    change (∏ link : original.molecule.data.incidence.Link,
      initialLinkRelaxedFactor
        (boundary (linkEquiv original.molecule lowest forest candidate link).1)
        d epsilon
        (initialLinkDistance
          (wellFormed original.molecule lowest forest candidate)
          input.labels z link)) = _
    exact (replacementFactor_eq_actual_relaxed_link_product original.molecule lowest
      forest candidate input.labels boundary epsilon z).symm
  let bottom := definition73BottomEndPhaseRestriction
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state).1
  unfold Proposition97Qualified.QualifiedSourceInput.originalPlusQ relaxedCandidatePlusInput
  change original.gain.factor d epsilon *
      (if state.2 ∈ definition73RealAssociatedTimeDomain original.molecule.data.layers input.tau then
        (candidateInput original lowest forest candidate boundary input).bottomWeight bottom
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

/-- **The typed candidate decomposition** for any source with `ellLo = 1` and a bottom
initial-link forest: the original complete PLUS functional (gain scalar once) is at most the sum
over the Proposition 10.1 candidates of the whole functionals of their regular inputs, on the
same schedule, presentations and full regular associated measure. -/
theorem original_plus_gain_lintegral_le_candidate_input_sum (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet original.molecule)) →
      InitialLinkBoundaryConvention)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon
      (initialLinkLabelSet original.molecule).card) :
    schedule.definition73FullRegularAssociatedLIntegral input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
      (fun state => ENNReal.ofReal (original.gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput input.full lowest.symm.le input.labels
            input.tau input.fA input.initialLinks) state)) ≤
      ∑ candidate : Candidate original.molecule,
        schedule.definition73FullRegularAssociatedLIntegral input.full
          original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
          (fun state => ENNReal.ofReal
            ((candidateInput original lowest forest candidate boundary input).originalPlusQ
              state)) := by
  simpa only [candidateInput_originalPlusQ_eq_relaxed] using
    (original_plus_gain_lintegral_le_candidate_sum original.molecule input.full lowest
      forest original.gain input.labels boundary input.presentations schedule
      input.tau positive small supportSmall input.fA input.initialLinks)

end Input

/-! ## The candidates of a whole class -/

section WholeClass

variable {parameters : Proposition325Parameters} {d : ℕ}

/-- FRONT's physical input of the quotient-out representative of a whole class: full, lowest
layer `1`, identity labels, the physical width, `f^A`, the original admissible initial-link
factor with the `near` convention and the canonical presentations. -/
def wholeClassSourceInput (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (target : ActualPositiveTruncationWholeClass caps s) :
    Proposition97Blueprint.SourceInput (Quotient.out target).1 d parameters.epsilon where
  dimension := hd
  full := (Quotient.out target).2.2.1
  lowest := (Quotient.out target).2.1.1.symm.le
  labels := Identity.equivFin
  tau := parameters.tau
  fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  initialLinks := AdmissibleInitialLinkFactor.ofBoundary
    (Quotient.out target).1.molecule.wellFormed Identity.equivFin parameters.epsilon
    (fun _ => InitialLinkBoundaryConvention.near)
  presentations :=
    (Quotient.out target).1.molecule.wellFormed.definition73AtomBranchPresentationFamily

/-- The regular qualified input of a candidate of a whole class (`near` convention on every new
link), on `Section15ClassCoverage.wholeClassCandidate target candidate`. -/
def wholeClassCandidateInput (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (target : ActualPositiveTruncationWholeClass caps s)
    (candidate : Candidate (Quotient.out target).1.molecule) :
    Proposition97Qualified.QualifiedSourceInput (wholeClassCandidate target candidate) .regular d
      parameters.epsilon :=
  candidateInput (Quotient.out target).1 (Quotient.out target).2.1.1
    (Quotient.out target).2.1.2.2.2.2.2.2.1 candidate
    (fun _ => InitialLinkBoundaryConvention.near)
    (wholeClassSourceInput (parameters := parameters) hd two f0 finite target)

/-- The full regular associated integral of a candidate input on the canonical schedule is its
normalized scheduled integral on the literal canonical source measure. -/
theorem fullRegularAssociatedLIntegral_eq_actualSource {source : InitialGainMolecule}
    {family : Proposition97Qualified.Family} {epsilon : ℝ}
    (input : Proposition97Qualified.QualifiedSourceInput source family d epsilon)
    (canonical : input.presentations =
      source.molecule.wellFormed.definition73AtomBranchPresentationFamily) :
    source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
        input.full source.molecule.wellFormed.linePathWellFormed input.presentations epsilon
        (fun state => ENNReal.ofReal (input.originalPlusQ state)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          epsilon) *
        ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
          ∂ActualNativeFreeSpine.actualSource source.molecule.data source.molecule.wellFormed d
            epsilon := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  congr 1
  rw [canonical, ActualNativeFreeSpine.actualSource,
    ← source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedMeasure_map_allEdge
      input.full source.molecule.wellFormed.linePathWellFormed
      source.molecule.wellFormed.definition73AtomBranchPresentationFamily epsilon,
    lintegral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- **B6.5c: the Proposition 10.1 candidate decomposition of a whole-class PLUS.** At every
whole truncation class, FRONT's whole-class PLUS (the `near` convention) is at most the sum over
the Proposition 10.1 candidates of the quotient-out representative of the normalized whole
integral of their regular inputs on the representative's canonical source measure. The only
premise is the Proposition 10.1 smallness of the initial-link support. -/
theorem wholeClassPLUS_le_candidate_sum (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (target : ActualPositiveTruncationWholeClass caps s)
    (supportSmall : InitialLinkSupportSmall d parameters.epsilon
      (initialLinkLabelSet (Quotient.out target).1.molecule).card) :
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
        parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
        target ≤
      ∑ candidate : Candidate (Quotient.out target).1.molecule,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Quotient.out target).1.molecule.data.incidence parameters.epsilon) *
          ∫⁻ raw, ENNReal.ofReal
            ((wholeClassCandidateInput (parameters := parameters) hd two f0 finite target
              candidate).originalPlusQ
              ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                (Quotient.out target).2.2.1).symm raw))
            ∂ActualNativeFreeSpine.actualSource (Quotient.out target).1.molecule.data
              (Quotient.out target).1.molecule.wellFormed d parameters.epsilon := by
  let representative := Quotient.out target
  let original := representative.1
  let input := wholeClassSourceInput (parameters := parameters) hd two f0 finite target
  let schedule := original.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  let W : ActualPositiveTruncationWholeClass caps s → ℝ≥0∞ :=
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
  have read : W target = W (Quotient.mk _ representative) :=
    congrArg W (Quotient.out_eq target).symm
  have plus : W target =
      schedule.definition73FullRegularAssociatedLIntegral input.full
        original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
        (fun state => ENNReal.ofReal (original.gain.factor d parameters.epsilon) * ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput input.full
              (Quotient.out target).2.1.1.symm.le input.labels input.tau input.fA
              input.initialLinks) state)) := by
    rw [read]
    change ENNReal.ofReal (original.gain.factor d parameters.epsilon) *
        schedule.definition73FullRegularAssociatedLIntegral input.full
          original.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
          (fun state => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput input.full
              (Quotient.out target).2.1.1.symm.le input.labels input.tau input.fA
              input.initialLinks) state)) = _
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_left_comm _ _ _
  change W target ≤ _
  rw [plus]
  refine (original_plus_gain_lintegral_le_candidate_input_sum original
    (Quotient.out target).2.1.1 (Quotient.out target).2.1.2.2.2.2.2.2.1
    (fun _ => InitialLinkBoundaryConvention.near) input schedule parameters.epsilon_positive
    parameters.epsilon_lt_one.le supportSmall).trans_eq ?_
  refine Finset.sum_congr rfl fun candidate _ => ?_
  exact fullRegularAssociatedLIntegral_eq_actualSource
    (wholeClassCandidateInput (parameters := parameters) hd two f0 finite target candidate) rfl

end WholeClass

/-! ## The support smallness of the truncation representatives -/

section Support

/-- **The Proposition 10.1 support smallness for the truncation sources**: one threshold, fixed
by `d` and `L` before `ε`, `Γ`, the width and the source, below which every source with the
page-178 count clauses at any layer has a small initial-link support (its support lines are at
most `|log ε|^(e)`, `e = proposition104SizeExponent + 1`). -/
theorem exists_truncation_support_threshold (d L : ℕ) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → 1 ≤ d →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        parameters.epsilon ≤ threshold →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          Section15QuantitativeCount.TruncationCountClauses (parameters.fParameters ell) source →
          InitialLinkSupportSmall d parameters.epsilon
            (initialLinkLabelSet source.molecule).card := by
  let exponent : ℕ := L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2 + 1
  obtain ⟨threshold, positive, payment⟩ :=
    exists_small_initialLinkSupport_of_log_bound d 1 (exponent : ℝ)
  refine ⟨threshold, positive, ?_⟩
  intro parameters sameDimension sameLength dimension logSmall epsilonSmall ell source clauses
  have sameExponent : parameters.proposition104SizeExponent + 1 = exponent := by
    unfold Proposition325Parameters.proposition104SizeExponent
      Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    simp only [sameDimension, sameLength, exponent]
  have positiveDimension : 1 ≤ parameters.scaleDimension := by
    rw [sameDimension]
    exact dimension
  have supportSize : (initialLinkLabelSet source.molecule).card ≤
      source.molecule.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact source.molecule.initialLinkParticleNumber_le_lineCount
  have capSize := Section15QuantitativeCount.truncationLineBound_cast_le parameters
    positiveDimension ell logSmall
  apply payment parameters.epsilon parameters.epsilon_positive epsilonSmall
  rw [one_mul, Real.rpow_natCast, ← sameExponent]
  exact (Nat.cast_le.mpr (supportSize.trans clauses.lineCount_le)).trans capSize

end Support

/-! ## The candidate count -/

section Count

open Section15QuantitativeTreeRemoval

/-- The initial-link support of a candidate is the original one (the support lines are read on
the unchanged incidence). -/
theorem normalized_initialSupportParticleNumber (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).initialSupportParticleNumber =
      original.initialSupportParticleNumber := by
  unfold InitialGainMolecule.initialSupportParticleNumber
  change (original.molecule.data.incidence.lineFinset.filter
    (fun line => (normalizedSource original lowest forest candidate).gain.LineHasInitialSupport
      (normalizedSource original lowest forest candidate).molecule.wellFormed line)).card = _
  exact congrArg Finset.card (Finset.filter_congr (fun line _ =>
    lineHasInitialSupport_iff_original original lowest forest candidate line))

/-- The initial-link support of the source is at most the corrected `ρ` of the removal of any
of its candidates: the support lines carry an initial link or a gain, so they are never
isolated empty top roots. -/
theorem initialLinkLabelSet_card_le_removalRho (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (initialLinkLabelSet original.molecule).card ≤
      (removal (normalizedSource original lowest forest candidate)).definition71Rho := by
  have support : (initialLinkLabelSet original.molecule).card ≤
      original.initialSupportParticleNumber := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber,
      original.initialSupportParticleNumber_eq]
    exact Nat.le_add_right _ _
  have kept := removal_initialSupportParticleNumber
    (normalizedSource original lowest forest candidate)
  rw [normalized_initialSupportParticleNumber] at kept
  have rho : (removal (normalizedSource original lowest forest candidate)).initialSupportParticleNumber ≤
      (removal (normalizedSource original lowest forest candidate)).definition71Rho := by
    unfold InitialGainMolecule.definition71Rho
    omega
  omega

/-- **The candidate count**: at most `|log ε|^(2 e ρ(M°))`, `e = proposition104SizeExponent + 1`,
for a source with the page-178 count clauses (`Γ + 2 ≤ |log ε|`), where `M°` is the removal of
any of its candidates. -/
theorem candidate_card_le_log_removalRho (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (clauses : Section15QuantitativeCount.TruncationCountClauses (parameters.fParameters ell)
      original)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (Fintype.card (Candidate original.molecule) : ℝ) ≤
      (|Real.log parameters.epsilon| ^ (parameters.proposition104SizeExponent + 1)) ^
        (2 * (removal (normalizedSource original lowest forest candidate)).definition71Rho) := by
  set q := |Real.log parameters.epsilon| with qDef
  have qOne : 1 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  set a := (initialLinkLabelSet original.molecule).card with aDef
  have sizeLines : (a : ℝ) ≤ q ^ (parameters.proposition104SizeExponent + 1) := by
    have supportLines : a ≤ original.molecule.data.incidence.lineCount := by
      rw [aDef, initialLinkLabelSet_card_eq_initialLinkParticleNumber]
      exact original.molecule.initialLinkParticleNumber_le_lineCount
    exact (Nat.cast_le.mpr (supportLines.trans clauses.lineCount_le)).trans
      (Section15QuantitativeCount.truncationLineBound_cast_le parameters dimension ell small)
  have base : 1 ≤ q ^ (parameters.proposition104SizeExponent + 1) := one_le_pow₀ qOne
  have rhoBound := initialLinkLabelSet_card_le_removalRho original lowest forest candidate
  calc
    (Fintype.card (Candidate original.molecule) : ℝ) ≤ ((a ^ (2 * a) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (candidate_card_le_pow original.molecule)
    _ = (a : ℝ) ^ (2 * a) := by push_cast; rfl
    _ ≤ (q ^ (parameters.proposition104SizeExponent + 1)) ^ (2 * a) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) sizeLines _
    _ ≤ _ := pow_le_pow_right₀ base (by omega)

end Count

end

end Boltzmann.Estimates.Section15SuppliedClassRateCandidates
