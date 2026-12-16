module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalEquation536SourceSplit
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# Fixed-tail integration of the physical equation-(5.36) source

At one ambient tail number `n`, the physical equation-(5.17) source in
equation (5.36) is already indexed by a regular strict pair fiber and by a
genuine retained exact-error fiber.  This file supplies the precise `L1`
boundary needed to pass the full tail integral through those two series.

The regular carrier is the complete strict pair-tail fiber of the preceding
reindexing theorem.  The exact-error carrier stops at the retained operator:
it records the Definition-5.11 error class, the admissible physical tail
subset, and the honest residual placement, but it does not repeat the
discarded-complement fiber already summed by that operator.

Every interchange below is obtained from `Definition538IntegralTsumBoundary`.
The hypotheses explicitly provide countability, integrability of each term,
and summability of the integrated pointwise norms.  Thus neither an integral
nor a `tsum` can acquire its fallback value.  The final fixed-`n` equality
keeps the ambient coefficient `1 / n!` literally unchanged and introduces no
epsilon power, molecule factorial, orbit factor, or equation-(5.32) majorant.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## The retained actual-error tail carrier -/

/-- The exact retained actual-error index after exposing its Definition-5.11
class, admissible tail subset, and honest residual physical placement.

There is deliberately no discarded-complement coordinate in this carrier:
that fiber has already been summed in
`physicalRetainedActualErrorOperator`. -/
abbrev Definition537PhysicalActualErrorRetainedTailIndex
    (n ell s : ℕ) (parameters : Definition57Parameters) :=
  Σ definition511Class : Definition511FError parameters ell s,
    Σ subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      Definition537PhysicalErrorTailPlacementFiber subset

/-- Exact equivalence between strict physical retained error classes and the
three-layer carrier used by the actual-error branch at fixed ambient tail
number. -/
def definition537PhysicalActualErrorRetainedTailEquiv
    (n ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation517PhysicalErrorRetainedClass
        (s + n) ell s parameters ≃
      Definition537PhysicalActualErrorRetainedTailIndex
        n ell s parameters where
  toFun retained := by
    let definition511Class :=
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        retained
    let definition511Fiber :
        Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
          (N := s + n) definition511Class :=
      ⟨retained, rfl⟩
    let subset :=
      definition537PhysicalErrorDefinition511FiberToTailSubset
        definition511Fiber
    exact ⟨definition511Class, subset, ⟨definition511Fiber, rfl⟩⟩
  invFun indexed := indexed.2.2.1.1
  left_inv retained := rfl
  right_inv indexed := by
    rcases indexed with
      ⟨definition511Class, subset, ⟨definition511Fiber, subset_eq⟩⟩
    rcases definition511Fiber with ⟨retained, definition511_eq⟩
    subst definition511Class
    subst subset
    rfl

/-! ## Literal tail-dependent source terms -/

/-- One regular strict physical source term on the full ambient tail
configuration, indexed by the complete Definition-5.11/tail/fiber carrier. -/
def definition537PhysicalRegularEquation517SourceTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (indexed : Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i))
    (tail : Boltzmann.Configuration d n) : ℝ :=
  let source := sources (s + n) (by omega)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  source.physicalRegularPairOperators indexed.2.2.2.1
    (definition536PreviousSignedSectorDensity data i (s + n)) output

/-- One genuine retained actual-error source term on the same full ambient
tail configuration. -/
def definition537PhysicalActualErrorEquation517SourceTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (indexed : Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i))
    (tail : Boltzmann.Configuration d n) : ℝ :=
  let source := sources (s + n) (by omega)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  source.physicalRetainedActualErrorOperator indexed.2.2.1.1
    (definition536PreviousSignedSectorDensity data i (s + n)) output

/-! ## Exact flattening of the pointwise source split -/

/-- The nested regular source value is the genuine series over the complete
regular pair-tail fiber index. -/
theorem definition537PhysicalRegularEquation517SourceTailValue_eq_tsum
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) :
    definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail =
      ∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail := by
  let source := sources (s + n) (by omega)
  let density := definition536PreviousSignedSectorDensity data i (s + n)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  let reindex := definition537PhysicalRegularPairTailFiberEquiv
    n (i.1 + 1) s (parameters.definition57ParametersAt i)
  calc
    definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail =
      ∑' pair, source.physicalRegularPairOperators pair density output := by
        unfold definition537PhysicalRegularEquation517SourceTailValue
        exact (definition537_tsum_regularPhysicalPair_eq_tailFibers
          (fun pair ↦ source.physicalRegularPairOperators pair density output)
          (source.physicalRegularPairOperators_pointwiseSummable
            density output)).symm
    _ = ∑' indexed,
        source.physicalRegularPairOperators
          (reindex.symm indexed) density output :=
      (reindex.symm.tsum_eq
        (fun pair ↦ source.physicalRegularPairOperators pair density output)).symm
    _ = ∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail := by
      apply tsum_congr
      intro indexed
      rfl

/-- The nested actual-error source value is the genuine series over the
retained Definition-5.11/tail/placement carrier. -/
theorem definition537PhysicalActualErrorEquation517SourceTailValue_eq_tsum
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) :
    definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail =
      ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail := by
  let source := sources (s + n) (by omega)
  let density := definition536PreviousSignedSectorDensity data i (s + n)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  let reindex := definition537PhysicalActualErrorRetainedTailEquiv
    n (i.1 + 1) s (parameters.definition57ParametersAt i)
  calc
    definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail =
      ∑' retained,
        source.physicalRetainedActualErrorOperator retained density output := by
        unfold definition537PhysicalActualErrorEquation517SourceTailValue
        exact
          (definition537_physicalErrorRetainedOperatorSeries_eq_definition511TailSigma
            source.physicalRetainedActualErrorOperator
            source.physicalRetainedActualErrorOperator_pointwiseSummable
            density output).symm
    _ = ∑' indexed,
        source.physicalRetainedActualErrorOperator
          (reindex.symm indexed) density output :=
      (reindex.symm.tsum_eq
        (fun retained ↦
          source.physicalRetainedActualErrorOperator retained density output)).symm
    _ = ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail := by
      apply tsum_congr
      intro indexed
      rfl

/-! ## The explicit fixed-tail `L1` boundary -/

/-- Sufficient analytic hypotheses for integrating both physical source
branches term by term at one ambient tail number.

The two countability witnesses are explicit because the strict physical
quotient carriers do not have global `Countable` instances.  The remaining
fields are exactly the hypotheses of `Definition538IntegralTsumBoundary` for
the two literal term families above. -/
structure Definition537PhysicalEquation536IntegralReindexingBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : Prop where
  /-- Countability of the complete regular pair-tail fiber carrier. -/
  regular_index_countable : Countable
    (Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i))
  /-- Every regular full-tail term is Bochner integrable. -/
  regular_term_integrable : ∀ indexed,
    Integrable
      (definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n indexed) volume
  /-- The integrated norms of the regular full-tail terms are summable. -/
  regular_integral_norm_summable : Summable fun indexed ↦
    ∫ tail,
      ‖definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n indexed tail‖ ∂volume
  /-- Countability of the retained actual-error tail carrier. -/
  actualError_index_countable : Countable
    (Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i))
  /-- Every retained actual-error full-tail term is Bochner integrable. -/
  actualError_term_integrable : ∀ indexed,
    Integrable
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n indexed) volume
  /-- The integrated norms of the retained actual-error terms are summable. -/
  actualError_integral_norm_summable : Summable fun indexed ↦
    ∫ tail,
      ‖definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n indexed tail‖ ∂volume

namespace Definition537PhysicalEquation536IntegralReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

/-- Configuration-space volume on one finite ambient tail is sigma-finite. -/
private theorem tailVolume_sigmaFinite :
    SigmaFinite
      (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- The regular integrated term family is genuinely summable. -/
theorem regular_integral_summable
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    Summable fun indexed : Definition537PhysicalRegularPairTailFiberIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i) ↦
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume := by
  letI := boundary.regular_index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.regular_term_integrable
      integral_norm_summable := boundary.regular_integral_norm_summable }
  exact integralBoundary.summable_integral

/-- The retained actual-error integrated term family is genuinely
summable. -/
theorem actualError_integral_summable
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    Summable fun indexed : Definition537PhysicalActualErrorRetainedTailIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i) ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume := by
  letI := boundary.actualError_index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.actualError_term_integrable
      integral_norm_summable := boundary.actualError_integral_norm_summable }
  exact integralBoundary.summable_integral

/-- The complete regular source value has a genuine Bochner integral. -/
theorem regular_sourceTailValue_integrable
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    Integrable (fun tail ↦
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail) volume := by
  letI := boundary.regular_index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.regular_term_integrable
      integral_norm_summable := boundary.regular_integral_norm_summable }
  rw [show (fun tail ↦
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail) =
      (fun tail ↦
        ∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
            n (i.1 + 1) s (parameters.definition57ParametersAt i),
          definition537PhysicalRegularEquation517SourceTailTerm
            data i family sources z n indexed tail) by
    funext tail
    exact definition537PhysicalRegularEquation517SourceTailValue_eq_tsum
      data i family sources z n tail]
  exact integralBoundary.integrable_tsum

/-- The complete retained actual-error source value has a genuine Bochner
integral. -/
theorem actualError_sourceTailValue_integrable
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    Integrable (fun tail ↦
      definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail) volume := by
  letI := boundary.actualError_index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.actualError_term_integrable
      integral_norm_summable := boundary.actualError_integral_norm_summable }
  rw [show (fun tail ↦
      definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail) =
      (fun tail ↦
        ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
            n (i.1 + 1) s (parameters.definition57ParametersAt i),
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z n indexed tail) by
    funext tail
    exact definition537PhysicalActualErrorEquation517SourceTailValue_eq_tsum
      data i family sources z n tail]
  exact integralBoundary.integrable_tsum

/-- The full regular source value is integrable and its tail integral is the
genuine series of regular term integrals. -/
theorem integral_regularSourceTailValue_eq_tsum_integral
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    (∫ tail,
        definition537PhysicalRegularEquation517SourceTailValue
          data i family sources z n tail ∂volume) =
      ∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
  letI := boundary.regular_index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.regular_term_integrable
      integral_norm_summable := boundary.regular_integral_norm_summable }
  rw [show (fun tail ↦
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail) =
      (fun tail ↦
        ∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
            n (i.1 + 1) s (parameters.definition57ParametersAt i),
          definition537PhysicalRegularEquation517SourceTailTerm
            data i family sources z n indexed tail) by
    funext tail
    exact definition537PhysicalRegularEquation517SourceTailValue_eq_tsum
      data i family sources z n tail]
  exact integralBoundary.integral_tsum_eq_tsum_integral

/-- The retained actual-error source value is integrable and its tail
integral is the genuine series of retained term integrals. -/
theorem integral_actualErrorSourceTailValue_eq_tsum_integral
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    (∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailValue
          data i family sources z n tail ∂volume) =
      ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
  letI := boundary.actualError_index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.actualError_term_integrable
      integral_norm_summable := boundary.actualError_integral_norm_summable }
  rw [show (fun tail ↦
      definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail) =
      (fun tail ↦
        ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
            n (i.1 + 1) s (parameters.definition57ParametersAt i),
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z n indexed tail) by
    funext tail
    exact definition537PhysicalActualErrorEquation517SourceTailValue_eq_tsum
      data i family sources z n tail]
  exact integralBoundary.integral_tsum_eq_tsum_integral

/-- The complete fixed-tail physical source integral is the sum of the two
genuine term-integral series. -/
theorem integral_sourceSplitTailValue_eq_tsum_integrals
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    (∫ tail,
        definition537PhysicalEquation517SourceSplitTailValue
          data i family sources z n tail ∂volume) =
      (∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume) +
      ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
  unfold definition537PhysicalEquation517SourceSplitTailValue
  rw [integral_add boundary.regular_sourceTailValue_integrable
    boundary.actualError_sourceTailValue_integrable]
  rw [boundary.integral_regularSourceTailValue_eq_tsum_integral]
  rw [boundary.integral_actualErrorSourceTailValue_eq_tsum_integral]

end Definition537PhysicalEquation536IntegralReindexingBoundary

/-! ## The fixed-`n` equation-(5.36) endpoint -/

/-- The termwise-integrated physical equation-(5.17) source summand at one
ambient tail number.  Its sole coefficient is the unchanged ambient
inverse factorial. -/
def definition537PhysicalEquation517IntegratedSourceCorrelationSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    ((∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i),
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume) +
    ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i),
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume)

/-- Exact fixed-`n` integral-reindexing prerequisite for the passage from
equation (5.36) to equation (5.37).  The finite-subset normalization step is
not performed here, and the coefficient `1 / n!` is not rewritten or
supplemented by any other factor. -/
theorem definition537PhysicalEquation517SourceCorrelationSummand_eq_integrated
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n =
      definition537PhysicalEquation517IntegratedSourceCorrelationSummand
        data i family sources z n := by
  unfold definition537PhysicalEquation517SourceCorrelationSummand
  unfold definition537PhysicalEquation517IntegratedSourceCorrelationSummand
  rw [boundary.integral_sourceSplitTailValue_eq_tsum_integrals]

end

end Boltzmann.HardSphere
