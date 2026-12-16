module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalEquation517Source
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPairTailFibers
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRetainedOperatorTailReindexing

/-!
# Physical equation-(5.17) source in the equation-(5.37) tail coordinates

For one ambient sector `N = s + n`, the strict physical source theorem
already splits the full truncated flow into its regular pair branch and its
genuine retained actual-error branch.  This file applies the exact physical
quotient equivalences to that equality.

The regular branch keeps the genuine discarded-complement fiber because its
later Penrose/complement-flow factorization is termwise.  The actual-error
branch has already summed that fiber into the retained error operator and is
reindexed only by the Definition-5.11 class, the admissible tail subset, and
the residual physical placement.  No integration, factorial collapse,
covariance, or orbit averaging is performed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

noncomputable section

namespace Definition536Equation517PhysicalAmbientSourceData

/-- The fixed-ambient physical equation-(5.17) source split, reindexed on the
exact carriers used before the factorial and orbit steps of equation (5.37).
Every displayed `tsum` is genuinely summable by inheritance from the concrete
equation-(5.25) source family. -/
theorem fullFlow_eq_regularTailFibers_add_actualErrorTailPlacements
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (n : ℕ) {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    (output : Definition51FullConfiguration d (s + n)) :
    definition536Equation517PreviousSignedFullFlow data i family (s + n)
        output =
      (∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
            ∑' complement :
                Definition510Equation517PhysicalRegularDiscardedComplementFiber
                  placement.1.1,
              source.physicalRegularPairOperators complement.1
                (definition536PreviousSignedSectorDensity data i (s + n))
                output) +
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
            n definition511Class,
          ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
            source.physicalRetainedActualErrorOperator placement.1.1
              (definition536PreviousSignedSectorDensity data i (s + n))
              output := by
  have split := congrFun
    source.fullFlow_eq_regularPair_add_retainedActualError_previousSigned
    output
  unfold definition536Equation517PreviousSignedFullFlow
  rw [split]
  change
    (∑' pair,
        source.physicalRegularPairOperators pair
          (definition536PreviousSignedSectorDensity data i (s + n)) output) +
      (∑' retained,
        source.physicalRetainedActualErrorOperator retained
          (definition536PreviousSignedSectorDensity data i (s + n)) output) = _
  congr 1
  · exact definition537_tsum_regularPhysicalPair_eq_tailFibers
      (fun pair ↦
        source.physicalRegularPairOperators pair
          (definition536PreviousSignedSectorDensity data i (s + n)) output)
      (source.physicalRegularPairOperators_pointwiseSummable
        (definition536PreviousSignedSectorDensity data i (s + n)) output)
  · exact
      definition537_physicalErrorRetainedOperatorSeries_eq_definition511TailSigma
        source.physicalRetainedActualErrorOperator
        source.physicalRetainedActualErrorOperator_pointwiseSummable
        (definition536PreviousSignedSectorDensity data i (s + n)) output

end Definition536Equation517PhysicalAmbientSourceData

end

end Boltzmann.HardSphere
