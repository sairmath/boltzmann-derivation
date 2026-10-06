module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorOrbitSupport
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegratedNormalizedTailReindexing

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-!
# Actual-error class-first reindexing on the physical paper-root source

This module proves the actual branch of equations (5.37)--(5.38) without
reusing the combined broad regular/error boundary.  Fixed-tail integration is
required only on the genuine retained actual-error carrier.  Subset covariance
is required only after the exact Definition-5.11 error class has physical
no-link support; unsupported classes have empty placement fibers.

The global boundary adds only norm summability of the class-first shifted
family.  Ambient product-norm summability, both Fubini orders, the original
actual ambient source series, and the exact shift `n = (|M|_p-s)+k` are
derived.  No realized-support family, full complementary flow, equation-(5.6)
bridge, post-`L1` orbit, unsigned upper term, or regular-source field occurs.
-/

private noncomputable instance actualErrorClassFirstTailVolumeSigmaFinite
    {d n : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-! ## Private support bookkeeping -/

/-- Every genuine retained actual-error placement has the
representative-independent physical no-link support of its class. -/
private theorem
    definition538PhysicalPaperRootActualErrorPlacement_implies_classSupport
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
    Definition511FErrorPhysicalSupport parameters ell s
      definition511Class := by
  let anchor := Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  let representative : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  have class_eq :
      definition511FErrorClass parameters ell s representative =
        definition511Class := by
    simpa only
      [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using anchor.definition511_eq
  exact
    (definition511FErrorPhysicalSupport_iff_representative_noLinks
      parameters ell s definition511Class representative class_eq).2
      anchor.error.2

/-- Hence an unsupported actual-error class has no genuine retained
placement over any admissible subset. -/
private theorem
    definition538PhysicalPaperRootActualErrorPlacement_isEmpty_of_unsupported
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (unsupported : ¬ Definition511FErrorPhysicalSupport parameters ell s
      definition511Class) :
    IsEmpty (Definition537PhysicalErrorTailPlacementFiber subset) :=
  ⟨fun placement ↦
    unsupported
      (definition538PhysicalPaperRootActualErrorPlacement_implies_classSupport
        placement)⟩

/-! ## Physical-support conditional subset covariance -/

/-- Exact subset covariance needed only for physically supported actual-error
classes.  No covariance field is imposed on an unsupported class. -/
structure Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : Prop where
  /-- On physical no-link support, every admissible subset aggregate equals
  the aggregate at the explicitly normalized subset of the same class. -/
  subset_eq_normalized :
    ∀ (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (_support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class)
      (nonroot_le :
        definition537Definition511FErrorParticleCount definition511Class - s ≤ n)
      (subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class),
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset =
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le)

private theorem definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovariance_toBroad
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (conditional : Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources z n) :
    Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
      data i family sources z n where
  subset_eq_normalized := by
    intro definition511Class nonroot_le subset
    by_cases support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class
    · exact conditional.subset_eq_normalized definition511Class support
        nonroot_le subset
    · letI : IsEmpty (Definition537PhysicalErrorTailPlacementFiber subset) :=
        definition538PhysicalPaperRootActualErrorPlacement_isEmpty_of_unsupported
          support
      let normalizedSubset :=
        definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
          n definition511Class nonroot_le
      letI : IsEmpty
          (Definition537PhysicalErrorTailPlacementFiber normalizedSubset) :=
        definition538PhysicalPaperRootActualErrorPlacement_isEmpty_of_unsupported
          support
      unfold definition537PhysicalActualErrorIntegratedSubsetSourceTerm
      simp

/-! ## Actual-only fixed-tail L1 data -/

/-- The actual-only fixed-tail `L1` data needed to interchange the full-tail
integral with the genuine retained actual-error source series. -/
structure Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : Prop where
  /-- Countability of the complete retained actual-error tail carrier. -/
  index_countable : Countable
    (Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i))
  /-- Every literal retained actual-error full-tail term is integrable. -/
  term_integrable : ∀ indexed,
    Integrable
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n indexed) volume
  /-- The integrated norms of all literal retained actual-error terms form a
  summable family. -/
  integral_norm_summable : Summable fun indexed ↦
    ∫ tail,
      ‖definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n indexed tail‖ ∂volume

namespace Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

private theorem integral_summable
    (boundary : Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n) :
    Summable fun indexed : Definition537PhysicalActualErrorRetainedTailIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i) ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume := by
  letI := boundary.index_countable
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.term_integrable
      integral_norm_summable := boundary.integral_norm_summable }
  exact integralBoundary.summable_integral

private theorem integral_source_eq_tsum_integral
    (boundary : Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n) :
    (∫ tail,
      definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail ∂volume) =
      ∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
          n (i.1 + 1) s (parameters.definition57ParametersAt i),
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
  letI := boundary.index_countable
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.term_integrable
      integral_norm_summable := boundary.integral_norm_summable }
  calc
    (∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailValue
          data i family sources z n tail ∂volume) =
      ∫ tail,
        ∑' indexed,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
      apply integral_congr_ae
      filter_upwards with tail
      exact definition537PhysicalActualErrorEquation517SourceTailValue_eq_tsum
        data i family sources z n tail
    _ = _ := integralBoundary.integral_tsum_eq_tsum_integral

private theorem integralSeries_eq_integratedSubsetBranch
    (boundary : Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n) :
    (∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i),
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume) =
      definition537PhysicalActualErrorIntegratedSubsetBranch
        data i family sources z n := by
  let term : Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i) → ℝ :=
    fun indexed ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume
  have termSummable : Summable term := boundary.integral_summable
  change (∑' indexed, term indexed) = _
  calc
    (∑' indexed, term indexed) =
        ∑' definition511Class, ∑' indexed,
          term ⟨definition511Class, indexed⟩ :=
      termSummable.tsum_sigma
    _ = ∑' definition511Class, ∑' subset,
          ∑' placement, term ⟨definition511Class, subset, placement⟩ := by
      apply tsum_congr
      intro definition511Class
      exact (termSummable.sigma_factor definition511Class).tsum_sigma
    _ = definition537PhysicalActualErrorIntegratedSubsetBranch
        data i family sources z n := by
      rfl

private theorem integratedSubsetClassSeries_summable
    (boundary : Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n) :
    Summable fun definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class,
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset := by
  let term : Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i) → ℝ :=
    fun indexed ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume
  have termSummable : Summable term := boundary.integral_summable
  have classSummable : Summable fun definition511Class ↦
      ∑' indexed, term ⟨definition511Class, indexed⟩ :=
    termSummable.sigma
  apply classSummable.congr
  intro definition511Class
  calc
    (∑' indexed, term ⟨definition511Class, indexed⟩) =
        ∑' subset, ∑' placement,
          term ⟨definition511Class, subset, placement⟩ :=
      (termSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class,
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset := by
      rfl

private theorem inverseFactorial_mul_integratedSubsetBranch_eq_normalized
    (boundary : Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n)
    (covariance : Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources z n) :
    definition48InverseFactorialReal n *
        definition537PhysicalActualErrorIntegratedSubsetBranch
          data i family sources z n =
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class := by
  let broadCovariance :=
    definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovariance_toBroad covariance
  let classTerm := fun definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset
  have classSummable : Summable classTerm :=
    boundary.integratedSubsetClassSeries_summable
  unfold definition537PhysicalActualErrorIntegratedSubsetBranch
  change definition48InverseFactorialReal n *
      (∑' definition511Class, classTerm definition511Class) = _
  calc
    definition48InverseFactorialReal n *
        (∑' definition511Class, classTerm definition511Class) =
        ∑' definition511Class,
          definition48InverseFactorialReal n *
            classTerm definition511Class :=
      (classSummable.tsum_mul_left
        (definition48InverseFactorialReal n)).symm
    _ = ∑' definition511Class,
          definition537PhysicalActualErrorNormalizedIntegratedClassTerm
            data i family sources z n definition511Class := by
      apply tsum_congr
      intro definition511Class
      by_cases nonroot_le :
          definition537Definition511FErrorParticleCount definition511Class - s ≤ n
      · simpa [classTerm,
          definition537PhysicalActualErrorNormalizedIntegratedClassTerm,
          nonroot_le] using
          broadCovariance.inverseFactorial_mul_subsetSeries_eq_normalized
            definition511Class nonroot_le
      · have classTerm_zero : classTerm definition511Class = 0 := by
          dsimp only [classTerm]
          calc
            (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
                n definition511Class,
              definition537PhysicalActualErrorIntegratedSubsetSourceTerm
                data i family sources z n definition511Class subset) =
                ∑' _subset : Definition537PhysicalErrorAdmissibleTailSubset
                    n definition511Class, (0 : ℝ) := by
              apply tsum_congr
              intro subset
              exact (nonroot_le
                (definition537_errorDefinition511_nonroot_le_ambientTail
                  subset)).elim
            _ = 0 := tsum_zero
        rw [classTerm_zero]
        simp [definition537PhysicalActualErrorNormalizedIntegratedClassTerm,
          nonroot_le]

private theorem inverseFactorial_mul_sourceIntegral_eq_normalized
    (boundary : Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n)
    (covariance : Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources z n) :
    definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailValue
            data i family sources z n tail ∂volume =
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class := by
  rw [boundary.integral_source_eq_tsum_integral,
    boundary.integralSeries_eq_integratedSubsetBranch]
  exact boundary.inverseFactorial_mul_integratedSubsetBranch_eq_normalized
    covariance

end Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary

/-! ## Ambient-first to class-first without broad covariance -/

private theorem definition538PhysicalPaperRootActualError_ambientNormSummableOfShifted
    {Class : Type*}
    (lowerBound : Class → ℕ)
    (ambient : ℕ → Class → ℝ)
    (shifted : Class → ℕ → ℝ)
    (shiftedNormSummable : Summable fun indexed : Class × ℕ ↦
      ‖shifted indexed.1 indexed.2‖)
    (shifted_eq : ∀ definitionClass k,
      ambient (lowerBound definitionClass + k) definitionClass =
        shifted definitionClass k)
    (unsupported_zero : ∀ definitionClass n,
      ¬ lowerBound definitionClass ≤ n → ambient n definitionClass = 0) :
    Summable fun indexed : ℕ × Class ↦
      ‖ambient indexed.1 indexed.2‖ := by
  have shiftedRowSummable : ∀ definitionClass : Class,
      Summable fun k : ℕ ↦ ‖shifted definitionClass k‖ := fun definitionClass ↦
    shiftedNormSummable.prod_factor definitionClass
  have ambientRowSummable : ∀ definitionClass : Class,
      Summable fun n : ℕ ↦ ‖ambient n definitionClass‖ := by
    intro definitionClass
    have shiftedAmbient : Summable fun k : ℕ ↦
        ‖ambient (lowerBound definitionClass + k) definitionClass‖ :=
      (shiftedRowSummable definitionClass).congr fun k ↦ by
        rw [shifted_eq]
    have lowerBounded : Summable
        (fun n : {n : ℕ // lowerBound definitionClass ≤ n} ↦
          ‖ambient n.1 definitionClass‖) :=
      (definition538_summable_tailIndex_iff
        (lowerBound definitionClass)
        (fun n ↦ ‖ambient n definitionClass‖)).2 shiftedAmbient
    have indicatorSummable : Summable
        ({n : ℕ | lowerBound definitionClass ≤ n}.indicator
          (fun n ↦ ‖ambient n definitionClass‖)) :=
      summable_subtype_iff_indicator.mp lowerBounded
    apply indicatorSummable.congr
    intro n
    by_cases supported : lowerBound definitionClass ≤ n
    · simp [Set.indicator, supported]
    · rw [unsupported_zero definitionClass n supported]
      simp [Set.indicator, supported]
  have outerShifted : Summable fun definitionClass : Class ↦
      ∑' k : ℕ, ‖shifted definitionClass k‖ :=
    shiftedNormSummable.prod
  have outerAmbient : Summable fun definitionClass : Class ↦
      ∑' n : ℕ, ‖ambient n definitionClass‖ := by
    apply outerShifted.congr
    intro definitionClass
    have supportSubset : Function.support
        (fun n : ℕ ↦ ‖ambient n definitionClass‖) ⊆
        {n : ℕ | lowerBound definitionClass ≤ n} := by
      intro n nonzero
      by_contra unsupported
      apply nonzero
      change ‖ambient n definitionClass‖ = 0
      rw [unsupported_zero definitionClass n unsupported, norm_zero]
    symm
    calc
      (∑' n : ℕ, ‖ambient n definitionClass‖) =
          ∑' n : {n : ℕ // lowerBound definitionClass ≤ n},
            ‖ambient n.1 definitionClass‖ :=
        (tsum_subtype_eq_of_support_subset supportSubset).symm
      _ = ∑' k : ℕ,
          ‖ambient (lowerBound definitionClass + k) definitionClass‖ :=
        definition538_tsum_tailIndex (lowerBound definitionClass)
          (fun n ↦ ‖ambient n definitionClass‖)
      _ = ∑' k : ℕ, ‖shifted definitionClass k‖ := by
        apply tsum_congr
        intro k
        rw [shifted_eq]
  have classAmbient : Summable fun indexed : Class × ℕ ↦
      ‖ambient indexed.2 indexed.1‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
      ⟨ambientRowSummable, outerAmbient⟩
  exact classAmbient.prod_symm

private theorem definition538PhysicalPaperRootActualError_ambientFirstEqClassFirstShifted
    {Class : Type*}
    (lowerBound : Class → ℕ)
    (ambient : ℕ → Class → ℝ)
    (shifted : Class → ℕ → ℝ)
    (shiftedNormSummable : Summable fun indexed : Class × ℕ ↦
      ‖shifted indexed.1 indexed.2‖)
    (shifted_eq : ∀ definitionClass k,
      ambient (lowerBound definitionClass + k) definitionClass =
        shifted definitionClass k)
    (unsupported_zero : ∀ definitionClass n,
      ¬ lowerBound definitionClass ≤ n → ambient n definitionClass = 0) :
    (∑' n : ℕ, ∑' definitionClass : Class,
        ambient n definitionClass) =
      ∑' definitionClass : Class, ∑' k : ℕ,
        shifted definitionClass k := by
  have ambientNormSummable := definition538PhysicalPaperRootActualError_ambientNormSummableOfShifted
    lowerBound ambient shifted shiftedNormSummable shifted_eq unsupported_zero
  have ambientSummable : Summable fun indexed : ℕ × Class ↦
      ambient indexed.1 indexed.2 := ambientNormSummable.of_norm
  calc
    (∑' n : ℕ, ∑' definitionClass : Class,
        ambient n definitionClass) =
        ∑' definitionClass : Class, ∑' n : ℕ,
          ambient n definitionClass := ambientSummable.tsum_comm.symm
    _ = ∑' definitionClass : Class, ∑' k : ℕ,
        shifted definitionClass k := by
      apply tsum_congr
      intro definitionClass
      have supportSubset : Function.support
          (fun n : ℕ ↦ ambient n definitionClass) ⊆
          {n : ℕ | lowerBound definitionClass ≤ n} := by
        intro n nonzero
        by_contra unsupported
        exact nonzero (unsupported_zero definitionClass n unsupported)
      calc
        (∑' n : ℕ, ambient n definitionClass) =
            ∑' n : {n : ℕ // lowerBound definitionClass ≤ n},
              ambient n.1 definitionClass :=
          (tsum_subtype_eq_of_support_subset supportSubset).symm
        _ = ∑' k : ℕ,
            ambient (lowerBound definitionClass + k) definitionClass :=
          definition538_tsum_tailIndex (lowerBound definitionClass)
            (fun n ↦ ambient n definitionClass)
        _ = ∑' k : ℕ, shifted definitionClass k := by
          apply tsum_congr
          intro k
          exact shifted_eq definitionClass k

/-- Minimal global data for the actual branch of the class-first equation-
(5.38) reindexing. -/
structure Definition538PhysicalPaperRootActualErrorClassFirstBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) where
  /-- Actual-only fixed-tail integration at every ambient tail count. -/
  integration : ∀ n,
    Definition537PhysicalPaperRootActualErrorIntegralReindexingBoundary
      data i family sources z n
  /-- Subset normalization only after physical no-link support is supplied. -/
  covariance : ∀ n,
    Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources z n
  /-- The sole global analytic input: absolute summability on the honest
  class-first shifted product carrier. -/
  shifted_product_norm_summable : Summable fun indexed :
      Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
    ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
      data i family sources z indexed.1 indexed.2‖

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s}

private theorem ambient_product_norm_summable
    (boundary : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources z) :
    Summable fun indexed :
        ℕ × Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ‖definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2‖ := by
  apply definition538PhysicalPaperRootActualError_ambientNormSummableOfShifted
    (fun definition511Class ↦
      definition537Definition511FErrorParticleCount definition511Class - s)
    (definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      data i family sources z)
    (definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
      data i family sources z)
    boundary.shifted_product_norm_summable
  · intro definition511Class k
    exact
      definition537PhysicalActualErrorNormalizedIntegratedClassTerm_shifted
        data i family sources z definition511Class k
  · intro definition511Class n unsupported
    unfold definition537PhysicalActualErrorNormalizedIntegratedClassTerm
    rw [dite_eq_right unsupported]

/-- The original actual ambient source series is genuinely summable.  Its
proof uses only the shifted product-norm field and the actual-only fixed-tail
identities. -/
theorem fixedSourceSeries_summable
    (boundary : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources z) :
    Summable fun n : ℕ ↦
      definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailValue
            data i family sources z n tail ∂volume := by
  have ambientFirstSummable := boundary.ambient_product_norm_summable.of_norm.prod
  apply ambientFirstSummable.congr
  intro n
  exact
    ((boundary.integration n).inverseFactorial_mul_sourceIntegral_eq_normalized
      (boundary.covariance n)).symm

/-- Exact actual-error equation-(5.38) reindexing.  The left keeps the
original ambient `1/n!`; the right has `n = (|M|_p-s)+k` and therefore the
literal `1/(|M|_p-s)!` and `1/k!` factors already present in its summand. -/
theorem eq_classFirstShifted
    (boundary : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources z) :
    (∑' n : ℕ,
      definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailValue
            data i family sources z n tail ∂volume) =
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources z definition511Class k := by
  calc
    (∑' n : ℕ,
        definition48InverseFactorialReal n *
          ∫ tail,
            definition537PhysicalActualErrorEquation517SourceTailValue
              data i family sources z n tail ∂volume) =
        ∑' n : ℕ,
          ∑' definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition537PhysicalActualErrorNormalizedIntegratedClassTerm
              data i family sources z n definition511Class := by
      apply tsum_congr
      intro n
      exact (boundary.integration n).inverseFactorial_mul_sourceIntegral_eq_normalized
        (boundary.covariance n)
    _ = _ := by
      apply definition538PhysicalPaperRootActualError_ambientFirstEqClassFirstShifted
        (fun definition511Class ↦
          definition537Definition511FErrorParticleCount definition511Class - s)
        (definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z)
        (definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
          data i family sources z)
        boundary.shifted_product_norm_summable
      · intro definition511Class k
        exact
          definition537PhysicalActualErrorNormalizedIntegratedClassTerm_shifted
            data i family sources z definition511Class k
      · intro definition511Class n unsupported
        unfold definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        rw [dite_eq_right unsupported]

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
