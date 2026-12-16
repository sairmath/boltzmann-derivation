module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegratedNormalizedTailReindexing

/-!
# Broad regular provenance from the paper-root class-first boundary

This module transports the support-aware paper-root regular equation-(5.38)
data back to the broad integrated-subset representation used by the combined
regular-plus-actual reindexing boundary.

The public exact bridge proves, for every ambient tail count, Definition-5.11
class, and admissible subset, that the broad integrated term is the
zero-extended realized, support-factorized placement series.  It is derived
term by term from the canonical paper-root zero extension; no equality of
total series is used to infer absolute summability.

That bridge has two consequences with no new premise: the local realized
aggregate covariance supplies the broad regular subset covariance, and the
paper-root shifted product-norm summability transports to the generic
ambient `(n,class)` product through the exact lower-bound shift.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem broadComplementIntegralSeries_eq_realized
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset) :
    (∑' complement :
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1.1,
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement.1, complement⟩ tail
        ∂volume) =
      ∑' complement :
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          (sources (s + n) (by omega)).core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            placement),
        ∫ tail,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume := by
  let source := sources (s + n) (by omega)
  let inclusion := fun complement :
      Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        source.core.two_le_Lambda
        (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
          placement) ↦
    (⟨⟨complement.1.1.1, complement.1.2⟩,
      complement.2⟩ :
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        placement.1.1.1)
  have inclusion_injective : Function.Injective inclusion := by
    intro first second equality
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have broadEquality : (inclusion first).1 = (inclusion second).1 :=
      congrArg Subtype.val equality
    exact congrArg
      (fun pair : Definition510Equation526PhysicalRegularPairClass
          (s + n) (i.1 + 1) s
            (parameters.definition57ParametersAt i) ↦ pair.1)
      broadEquality
  let broadTerm := fun complement :
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        placement.1.1.1 ↦
    ∫ tail,
      definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n
          ⟨definition511Class, subset, placement.1, complement⟩ tail
      ∂volume
  have support : Function.support broadTerm ⊆ Set.range inclusion := by
    intro complement nonzero
    by_cases inRange : complement.1.1 ∈ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := s + n) (ell := i.1 + 1) (s := s)
          (parameters := parameters.definition57ParametersAt i)
          (s_le_N := by omega) source.core.two_le_Lambda)
    · let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            (s + n) (i.1 + 1) s
              (parameters.definition57ParametersAt i) (by omega)
              source.core.two_le_Lambda :=
        ⟨complement.1.1, inRange⟩
      let regular :
          Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
            (s + n) (i.1 + 1) s
              (parameters.definition57ParametersAt i) (by omega)
              source.core.two_le_Lambda :=
        ⟨realized, complement.1.2⟩
      let realizedComplement :
          Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
            source.core.two_le_Lambda
            (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
              placement) :=
        ⟨regular, complement.2⟩
      exact ⟨realizedComplement, rfl⟩
    · exfalso
      apply nonzero
      change (∫ tail,
        source.physicalRegularPairOperators complement.1
          (definition536PreviousSignedSectorDensity data i (s + n))
          ((definition51FullConfigurationEquiv d (s + n)).symm
            (Boltzmann.Statistical.appendConfiguration z tail))
          ∂volume) = 0
      have operatorZero : source.physicalRegularPairOperators complement.1 = 0 := by
        change source.physicalPairOperators complement.1.1 = 0
        exact source.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
          complement.1.1 inRange
      simp [operatorZero]
  change (∑' complement, broadTerm complement) = _
  calc
    (∑' complement, broadTerm complement) =
        ∑' complement, broadTerm (inclusion complement) :=
      (Function.Injective.tsum_eq (g := inclusion) inclusion_injective
        support).symm
    _ = _ := by
      apply tsum_congr
      intro complement
      rfl

/-- The broad integrated regular term at one exact class/subset is its
paper-root realized, support-factorized placement series.  Broad placements
outside the canonical realized range contribute zero term by term. -/
theorem
    definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z)
    (n : ℕ)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset =
      ∑' placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources (s + n) (by omega)) subset,
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z n (boundary.penroseBlock n)
            (boundary.factorization n) subset placement := by
  let source := sources (s + n) (by omega)
  let inclusion := fun placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset ↦ placement.1
  let broadTerm := fun placement :
      Definition537PhysicalRegularTailPlacementFiber subset ↦
    ∑' complement :
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1,
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail
        ∂volume
  have support : Function.support broadTerm ⊆ Set.range inclusion := by
    intro placement nonzero
    by_cases retainedSupported : placement.1.1 ∈ Set.range
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          (N := s + n) (ell := i.1 + 1) (s := s)
          (parameters := parameters.definition57ParametersAt i)
          (s_le_N := by omega) source.core.two_le_Lambda)
    · exact ⟨⟨placement, retainedSupported⟩, rfl⟩
    · exfalso
      apply nonzero
      dsimp only [broadTerm]
      rw [show (fun complement :
          Definition510Equation517PhysicalRegularDiscardedComplementFiber
            placement.1.1 ↦
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume) = 0 by
        funext complement
        by_cases pairSupported : complement.1.1 ∈ Set.range
            (definition510Equation526PhysicalPaperRootForwardMap
              (N := s + n) (ell := i.1 + 1) (s := s)
              (parameters := parameters.definition57ParametersAt i)
              (s_le_N := by omega) source.core.two_le_Lambda)
        · exfalso
          apply retainedSupported
          let realized :
              Definition510Equation526PhysicalPaperRootRealizedPairClass
                (s + n) (i.1 + 1) s
                  (parameters.definition57ParametersAt i) (by omega)
                  source.core.two_le_Lambda :=
            ⟨complement.1.1, pairSupported⟩
          let regular :
              Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
                (s + n) (i.1 + 1) s
                  (parameters.definition57ParametersAt i) (by omega)
                  source.core.two_le_Lambda :=
            ⟨realized, complement.1.2⟩
          exact ⟨regular, complement.2⟩
        · have operatorZero :
              source.physicalRegularPairOperators complement.1 = 0 := by
            change source.physicalPairOperators complement.1.1 = 0
            exact
              source.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
                complement.1.1 pairSupported
          change (∫ tail,
            source.physicalRegularPairOperators complement.1
              (definition536PreviousSignedSectorDensity data i (s + n))
              ((definition51FullConfigurationEquiv d (s + n)).symm
                (Boltzmann.Statistical.appendConfiguration z tail))
              ∂volume) = 0
          simp [operatorZero]]
      exact tsum_zero
  unfold definition537PhysicalRegularIntegratedSubsetSourceTerm
  change (∑' placement, broadTerm placement) = _
  calc
    (∑' placement, broadTerm placement) =
        ∑' placement, broadTerm (inclusion placement) :=
      (Function.Injective.tsum_eq (g := inclusion) Subtype.val_injective
        support).symm
    _ = _ := by
      apply tsum_congr
      intro placement
      dsimp only [broadTerm, inclusion]
      rw [broadComplementIntegralSeries_eq_realized (z := z) placement]
      exact
        (boundary.integration n).realizedComplementIntegralSeries_eq_supportedFactorizedRetainedIntegral
          definition511Class subset placement

/-- The generic shifted regular class term is exactly the honest paper-root
zero-extended orbit term, including both inverse factorials. -/
private theorem
    definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm_eq_paperRootZeroExtended
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) :
    definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k =
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources z boundary.penroseBlock boundary.factorization
          boundary.localOrbit definition511Class k := by
  let q := definition538PhysicalPaperRootRegularNonrootCount definition511Class
  let n := q + k
  let canonical :=
    definition537PhysicalRegularNormalizedAdmissibleTailSubset
      n definition511Class (by
        dsimp only [n, q, definition538PhysicalPaperRootRegularNonrootCount]
        omega)
  by_cases supported :
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
        definition511Class k
  · let localOrbit := boundary.localOrbit definition511Class k supported
    rw [definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
      dite_eq_left supported]
    change
      (definition48InverseFactorialReal q *
          definition48InverseFactorialReal k) *
          definition537PhysicalRegularIntegratedSubsetSourceTerm
            data i family sources z n definition511Class canonical =
        definition48InverseFactorialReal k *
          localOrbit.fullOrbit.normalizedOrbitAverage
            (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
              data i family sources z n (boundary.penroseBlock n)
                (boundary.factorization n) localOrbit.representative.1)
    rw [definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized
      boundary n
      definition511Class canonical]
    rw [localOrbit.aggregateCovariance.subset_tsum_eq_representative canonical]
    rw [localOrbit.fullOrbit.tsum_eq_permutationSum]
    unfold
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary.normalizedOrbitAverage
    dsimp only [n, q, definition538PhysicalPaperRootRegularNonrootCount]
    ring
  · rw [
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
      dite_eq_right supported]
    change
      (definition48InverseFactorialReal q *
          definition48InverseFactorialReal k) *
          definition537PhysicalRegularIntegratedSubsetSourceTerm
            data i family sources z n definition511Class canonical = 0
    have subsetZero :
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class canonical = 0 := by
      rw [definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized
        boundary n
        definition511Class canonical]
      rw [show (fun placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources (s + n) (by omega)) canonical ↦
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z n (boundary.penroseBlock n)
            (boundary.factorization n) canonical placement) = 0 by
        funext placement
        exact (supported ⟨⟨canonical, placement⟩⟩).elim]
      exact tsum_zero
    rw [subsetZero, mul_zero]

private theorem ambientNormSummableOfShifted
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

namespace Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary

/-- The paper-root shifted product-norm boundary transports to the generic
ambient `(n,class)` regular product by the exact zero-extension bridge. -/
theorem regular_product_norm_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    Summable fun indexed : ℕ × Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ‖definition537PhysicalRegularNormalizedIntegratedClassTerm
        data i family sources z indexed.1 indexed.2‖ := by
  have shiftedNormSummable : Summable fun indexed :
      Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
    ‖definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
      data i family sources z indexed.1 indexed.2‖ :=
    boundary.shifted_product_norm_summable.congr fun indexed ↦ by
      rw [
        definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm_eq_paperRootZeroExtended
          boundary indexed.1 indexed.2]
  apply ambientNormSummableOfShifted
    (fun definition511Class ↦
      definition537Definition511FParticleCount definition511Class - s)
    (definition537PhysicalRegularNormalizedIntegratedClassTerm
      data i family sources z)
    (definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
      data i family sources z)
    shiftedNormSummable
  · intro definition511Class k
    exact
      definition537PhysicalRegularNormalizedIntegratedClassTerm_shifted
        data i family sources z definition511Class k
  · intro definition511Class n unsupported
    unfold definition537PhysicalRegularNormalizedIntegratedClassTerm
    rw [dite_eq_right unsupported]

private theorem realizedRegularPlacement_isEmpty_of_notSupport
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (notSupport : ¬
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
        definition511Class k)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition538PhysicalPaperRootRegularNonrootCount definition511Class + k)
      definition511Class) :
    IsEmpty
      (Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources
          (s + (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)) (by omega)) subset) :=
  ⟨fun placement ↦ notSupport ⟨⟨subset, placement⟩⟩⟩

/-- Exact promotion of support-aware realized aggregate covariance to the
broad regular integrated-subset covariance. -/
theorem regularCovariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    ∀ n,
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n := by
  intro n
  refine { subset_eq_normalized := ?_ }
  intro definition511Class nonroot_le subset
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le nonroot_le
  let normalizedSubset :=
    definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class (by omega)
  calc
    definition537PhysicalRegularIntegratedSubsetSourceTerm data i family
        sources z
        (definition537Definition511FParticleCount definition511Class - s + k)
        definition511Class subset =
      ∑' placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources
              (s + (definition537Definition511FParticleCount
                definition511Class - s + k)) (by omega)) subset,
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z
            (definition537Definition511FParticleCount
              definition511Class - s + k)
            (boundary.penroseBlock
              (definition537Definition511FParticleCount
                definition511Class - s + k))
            (boundary.factorization
              (definition537Definition511FParticleCount
                definition511Class - s + k)) subset placement :=
      definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized
        boundary
        (definition537Definition511FParticleCount definition511Class - s + k)
        definition511Class subset
    _ = ∑' placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources
              (s + (definition537Definition511FParticleCount
                definition511Class - s + k)) (by omega)) normalizedSubset,
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z
            (definition537Definition511FParticleCount
              definition511Class - s + k)
            (boundary.penroseBlock
              (definition537Definition511FParticleCount
                definition511Class - s + k))
            (boundary.factorization
              (definition537Definition511FParticleCount
                definition511Class - s + k)) normalizedSubset placement := by
      by_cases supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k
      · let orbitBoundary :=
          boundary.localOrbit definition511Class k supported
        exact
          (orbitBoundary.aggregateCovariance.subset_tsum_eq_representative
            subset).trans
            (orbitBoundary.aggregateCovariance.subset_tsum_eq_representative
              normalizedSubset).symm
      · letI : IsEmpty
            (Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
              (sources
                (s + (definition537Definition511FParticleCount
                  definition511Class - s + k)) (by omega)) subset) :=
          realizedRegularPlacement_isEmpty_of_notSupport supported subset
        letI : IsEmpty
            (Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
              (sources
                (s + (definition537Definition511FParticleCount
                  definition511Class - s + k)) (by omega)) normalizedSubset) :=
          realizedRegularPlacement_isEmpty_of_notSupport supported
            normalizedSubset
        simp
    _ = definition537PhysicalRegularIntegratedSubsetSourceTerm data i family
          sources z
          (definition537Definition511FParticleCount definition511Class - s + k)
          definition511Class normalizedSubset :=
      (definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized
        boundary
        (definition537Definition511FParticleCount definition511Class - s + k)
        definition511Class normalizedSubset).symm

end Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary

end

end Boltzmann.HardSphere
