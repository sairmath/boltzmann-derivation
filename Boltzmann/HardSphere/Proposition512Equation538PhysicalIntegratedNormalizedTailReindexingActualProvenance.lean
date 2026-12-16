module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorClassFirst

/-!
# Actual provenance for the broad equation-(5.38) reindexing boundary

The paper-root actual-error class-first boundary already contains the exact
fixed-tail integration, support-conditional subset covariance, and shifted
product-norm summability data for the actual branch.  This file transports
those data into the corresponding three actual-error fields of the broader
regular-plus-actual equation-(5.38) boundary.

The regular branch is unchanged.  Its broad fixed-tail countability,
termwise integrability, integrated-norm summability, aggregate subset
covariance, and ambient product-norm summability remain explicit inputs.  In
particular, no realized-support regular boundary is silently upgraded to the
broad placement/complement carrier.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

private theorem actualErrorAmbientProductNormSummableOfShifted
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

private theorem actualErrorCovarianceToBroad
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (conditional :
      Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
        data i family sources z n) :
    Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
      data i family sources z n where
  subset_eq_normalized := by
    intro definition511Class nonroot_le subset
    have placementSupport : ∀
        {candidateSubset : Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class},
        Definition537PhysicalErrorTailPlacementFiber candidateSubset →
          Definition511FErrorPhysicalSupport
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class := by
      intro candidateSubset placement
      let anchor := Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
      let representative : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      have class_eq :
          definition511FErrorClass (parameters.definition57ParametersAt i)
              (i.1 + 1) s representative = definition511Class := by
        simpa only
          [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
          using anchor.definition511_eq
      exact
        (definition511FErrorPhysicalSupport_iff_representative_noLinks
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class representative class_eq).2 anchor.error.2
    by_cases support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class
    · exact conditional.subset_eq_normalized definition511Class support
        nonroot_le subset
    · letI : IsEmpty (Definition537PhysicalErrorTailPlacementFiber subset) :=
        ⟨fun placement ↦ support (placementSupport placement)⟩
      let normalizedSubset :=
        definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
          n definition511Class nonroot_le
      letI : IsEmpty
          (Definition537PhysicalErrorTailPlacementFiber normalizedSubset) :=
        ⟨fun placement ↦ support (placementSupport placement)⟩
      unfold definition537PhysicalActualErrorIntegratedSubsetSourceTerm
      simp

/-- Construct the broad equation-(5.38) reindexing boundary from its five
regular-side inputs and the existing paper-root actual class-first boundary.

The actual fixed-tail integration fields are copied on the identical retained
actual-error carrier.  Support-conditional covariance extends to all error
classes because an unsupported class has no residual placement, and the
shifted product-norm field transports to the ambient product by the exact
lower-bound reindexing `n = (|M|_p-s)+k`. -/
theorem
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources z)
    (regular_index_countable : ∀ n, Countable
      (Definition537PhysicalRegularPairTailFiberIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i)))
    (regular_term_integrable : ∀ n indexed,
      Integrable
        (definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed) volume)
    (regular_integral_norm_summable : ∀ n, Summable fun indexed ↦
      ∫ tail,
        ‖definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail‖ ∂volume)
    (regularCovariance : ∀ n,
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (regular_product_norm_summable : Summable fun indexed :
        ℕ × Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ‖definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2‖) :
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z where
  integration := fun n ↦
    { regular_index_countable := regular_index_countable n
      regular_term_integrable := regular_term_integrable n
      regular_integral_norm_summable := regular_integral_norm_summable n
      actualError_index_countable :=
        (actualClassFirst.integration n).index_countable
      actualError_term_integrable :=
        (actualClassFirst.integration n).term_integrable
      actualError_integral_norm_summable :=
        (actualClassFirst.integration n).integral_norm_summable }
  regularCovariance := regularCovariance
  actualErrorCovariance := fun n ↦
    actualErrorCovarianceToBroad (actualClassFirst.covariance n)
  regular_product_norm_summable := regular_product_norm_summable
  actualError_product_norm_summable := by
    apply actualErrorAmbientProductNormSummableOfShifted
      (fun definition511Class ↦
        definition537Definition511FErrorParticleCount definition511Class - s)
      (definition537PhysicalActualErrorNormalizedIntegratedClassTerm
        data i family sources z)
      (definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources z)
      actualClassFirst.shifted_product_norm_summable
    · intro definition511Class k
      exact
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm_shifted
          data i family sources z definition511Class k
    · intro definition511Class n unsupported
      unfold definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      rw [dite_eq_right unsupported]

end

end Boltzmann.HardSphere
